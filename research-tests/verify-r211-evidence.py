#!/usr/bin/env python3
"""Compiler-free R211 verification: run in the evidence checkout with Python 3.
Checks source blobs/commit links, all streamed archive members, the direct
import graph, predecessor evidence chronology, and the frozen boundaries.
TTC fingerprints are recorded metadata, not reconstructed binaries.
"""
import collections, hashlib, json, pathlib, re, subprocess, tarfile
D=pathlib.Path(__file__).resolve().parent
ROOT=D.parent
PREFIX='O6-R211-'
def dig(data):return hashlib.sha256(data).hexdigest()
def digest_file(p):
    with p.open('rb') as f:
        h=hashlib.sha256()
        for chunk in iter(lambda:f.read(2*1024*1024),b''):h.update(chunk)
    return h.hexdigest()
def git(*args):return subprocess.check_output(['git',*args],cwd=ROOT)
def load(name):return json.loads((D/(PREFIX+name+'.json')).read_bytes())
def blob(commit,p):return git('show',commit+':'+p)
plan=load('FULL-PLAN'); disp=load('FULL-DISPOSITION'); summary=load('SUMMARY'); report=load('SOURCE-RECEIPTS'); man=load('ARCHIVE-MANIFEST'); needs=load('NEEDS-DISPOSITION')
source=summary['sourceHead']; start=summary['start']; archive=D/(PREFIX+'EVIDENCE.tar.gz')
assert source==plan['sourceHead']==disp['plannedSourceHead']==report['sourceHead']==man['sourceHead']
assert digest_file(archive)==man['archiveSHA256']==summary['archiveSHA256']
assert len(man['members'])==man['memberCount']==summary['archiveMembers']
assert archive.stat().st_size==man['archiveBytes']==summary['archiveBytes']
tracked=[p for p in git('ls-tree','-r','--name-only',source,'--','src/','research/','research-tests/').decode().splitlines() if p.endswith('.idr')]
nodes={n['path']:n for n in plan['nodes']}; statuses={e['path']:e for e in disp['entries']}
assert list(nodes)==list(statuses) and len(nodes)==plan['total']==disp['plannedCount']==disp['count']==summary['fullPaths']
assert set(tracked)==set(nodes) and len(tracked)==len(nodes)
by_module={n['module']:n['path'] for n in nodes.values()};assert len(by_module)==len(nodes)
positions={p:i for i,p in enumerate(nodes)}
for p,n in nodes.items():
    raw=blob(source,p);s=raw.decode()
    assert dig(raw)==n['sourceSHA256']==statuses[p]['sourceSHA256']
    assert re.search(r'^module\s+([\w.]+)',s,re.M)[1]==n['module']
    modules=list(dict.fromkeys(re.findall(r'^import\s+(?:public\s+)?([\w.]+)',s,re.M)))
    assert modules==n['directImports']
    direct=[by_module[m] for m in modules if m in by_module]
    assert direct==n['projectDependencies'] and all(positions[d]<positions[p] for d in direct)
    assert n['projectTransitiveDependencies']==sorted(set(direct).union(*(nodes[d]['projectTransitiveDependencies'] for d in direct)))
    assert n['missingProjectImports']==[m for m in modules if m.startswith('DGamma.') and m not in by_module]
assert sum(len(n['projectDependencies']) for n in nodes.values())==summary['directProjectEdges']
for p,h in plan['negativeAuthoritySHA256'].items(): assert dig(blob(source,p))==h
P=json.loads(blob(source,'research-tests/O6-R205-VALIDATION-PLAN.json')); N=json.loads(blob(source,'research-tests/O6-R205-NEGATIVE-PREFLIGHT.json'))
authority={t['path']:(t['sourceSHA256'],t['symbol'],t['expectedDiagnostic']) for t in P['targets'] if t.get('expectedDiagnostic') and t.get('symbol')}
authority.update({p:(d['sourceSHA256'],d['symbol'],d['expectedDiagnostic']) for p,d in N['contracts'].items()})
for p,n in nodes.items():
    if n['negativeContract']:
        d=n['negativeContract']; assert (n['sourceSHA256'],d['symbol'],d['expectedDiagnostic'])==authority[p]
    else: assert p not in authority
sizes={}; hashes={}; retained={}
with tarfile.open(archive,mode='r|gz') as t:
    for member in t:
        k=member.name; assert member.isfile() and pathlib.PurePath(k).name==k and k not in hashes and not k.endswith(('.ttc','.ttm'))
        data=t.extractfile(member).read(); hashes[k]=dig(data); sizes[k]=len(data)
        if k.endswith(('.imports.json','.sources.json','.log')) or k in ('ledger.jsonl','commit-receipts.jsonl','initial-authentication.json'):
            retained[k]=data
assert {p:{'sha256':h,'bytes':sizes[p]} for p,h in hashes.items()}==man['members']
assert hashes['full-validation-plan.json']==digest_file(D/(PREFIX+'FULL-PLAN.json'))==summary['planSHA256']==disp['fullPlanSHA256']
assert hashes['full-validation-disposition.json']==digest_file(D/(PREFIX+'FULL-DISPOSITION.json'))==summary['dispositionSHA256']
ledger=[json.loads(line) for line in retained['ledger.jsonl'].splitlines()]; R={r['unit']:r for r in ledger}
assert len(R)==len(ledger)==summary['totalNative'] and all(a['end']<=b['start'] for a,b in zip(ledger,ledger[1:]))
for r in ledger:
    u=r['unit']; p=r['path']; q=json.loads(retained[u+'.sources.json'])
    for k,s in [('sourceSHA256','.source'),('streamSHA256','.log'),('sourceManifestSHA256','.sources.json'),('runnerSHA256','.runner.py'),('commonSHA256','.common.py')]:assert r[k]==hashes[u+s],(u,k)
    assert q[p if p!='package' else 'dgamma.ipkg']==r['sourceSHA256']
    assert r['compilerIdentity']['seedSupport']==summary['supportSolutionSeed']
    assert r['rssLimitKiB']==(52 if p.endswith('/CP5ConfluenceLocalDiamondSpike.idr') else 48)*1024*1024
    if r['passed']:
        assert r['maxSampleRSSKiB']<=r['rssLimitKiB'] and not any(r[k] for k in ['resourceStopped','productionSeedError','targetMutationDetected','interrupted','unexpectedBuilding','multipleOwnedCompilers','deadlineStopped'])
        assert r['fresh'] and r['targetTTCFreshStamp']
        assert r['buildingLines']==([] if p=='package' else [n for n in r['buildingLines'] if n==nodes[p]['module']+' ('+r['compilerIdentity']['cwd']+'/'+p+')'])
        if p!='package': assert len(r['buildingLines'])==1
        if r['expectedDiagnostic']:
            assert r['exit']==1 and r['symbol'].encode() in retained[u+'.log'] and r['expectedDiagnostic'].encode() in retained[u+'.log']
        else: assert r['exit']==0 and 'Error:' not in retained[u+'.log'].decode()
    if r['importPinsSHA256']: assert hashes[u+'.imports.json']==r['importPinsSHA256']
pack=R['VFULL-PACKAGE']; assert pack==disp['package']
if pack['passed']: assert pack['exit']==0 and pack['buildingLines']==[] and pack['seededPackageNoBuilding']
for p,e in statuses.items():
    n=nodes[p];status=e['status']
    if status in ('fresh own positive PASS','fresh expected-negative contract PASS','fresh own BROKEN'):
        u=e['invocation']; r=R[u]; assert u.startswith('VFULL-') and r['path']==p and r['headAtEnd']==source
        assert hashes[u+'.json']==e['recordSHA256'] and r['sourceSHA256']==n['sourceSHA256'] and r['fresh']
        assert r['buildingLines']==[n['module']+' ('+r['compilerIdentity']['cwd']+'/'+p+')']
        pins=json.loads(retained[u+'.imports.json']); assert set(pins)==set(n['projectTransitiveDependencies'])
        for dep,pin in pins.items():
            prev=statuses[dep]; assert prev['usableAsImport'] and prev['sourceSHA256']==pin['sha']
            assert positions[dep]<positions[p] and prev['evidenceFinishedUTC']==pin['evidenceFinishedUTC']<=r['start']
            assert prev['invocation']==pin['evidence'] and (prev.get('targetTTC') or prev['seedTTC'])==pin['pin']
        if status=='fresh own positive PASS':
            assert r['passed'] and r['exit']==0 and e['usableAsImport'] and e['targetTTC']==r['targetTTC']
        elif status=='fresh expected-negative contract PASS':
            assert r['passed'] and r['exit']==1 and not e['usableAsImport'] and r['contractUsed']==n['negativeContract']
        else: assert not r['passed'] and not e['usableAsImport']
    elif status=='blocked by untrusted/missing import':
        bad=[d for d in n['projectDependencies'] if not statuses[d]['usableAsImport']]
        roots=sorted(set(r for d in bad for r in statuses[d]['rootCauses'])|set(n['missingProjectImports']))
        assert bad==e['blockedDependencies'] and roots==e['rootCauses'] and roots and not e['usableAsImport']
    elif status.startswith('seeded production'):
        assert pack['passed'] and p.startswith('src/') and e['usableAsImport'] and e['invocation']=='VFULL-PACKAGE'
    else: assert not e['usableAsImport']
assert dict(collections.Counter(e['status'] for e in statuses.values()))==disp['counts']==summary['finalCounts']
assert [json.loads(l) for l in retained['commit-receipts.jsonl'].splitlines()]==report['commits']
parent=start
for c in report['commits']:
    commit=c['afterCommit']; assert parent==c['beforeCommit']==git('rev-parse',commit+'^').decode().strip()
    assert set(git('diff','--name-only',parent,commit).decode().splitlines())==set(c['hashes'])
    for p,h in c['hashes'].items():
        assert dig(blob(commit,p))==h['after']
        if c['unit']!='ARTIFACT':
            r=R[c['unit']]; assert r['sourceSHA256']==h['after'] and r['headAtEnd']==parent and r['passed'] and r['exit']==0
    parent=commit
assert parent==source and len(report['declarationOrigins'])==summary['sourceCommits']==sum(c['unit']!='ARTIFACT' for c in report['commits'])
assert not git('diff','--name-only','452420c7',source,'--','src/','dgamma.ipkg')
assert git('rev-parse',source+':src/DGamma/CP3.idr').decode().strip()==summary['CP3']=='eeaa70aa4414648bb2a1173d58244267997d16d7'
assert dig(blob(source,'src/DGamma/CP3StatementChecks.idr'))==summary['CP3StatementChecksSHA']=='4f6fee4bd1d937a7836d7ce61ed7c91e782f6ed82b3766a7164b7f4316659fab'
frozen=json.loads(blob(source,'research-tests/O6-R205-POST-FROZEN-BASELINE.json'))['frozen']
assert frozen==summary['protected']
for p,h in frozen['protectedModuleHashes'].items(): assert dig(blob(source,p))==h
local=blob(source,'research/DGamma/CP5ConfluenceLocalDiamondSpike.idr')
cross=blob(source,'research/DGamma/CP5ConfluenceCrossTraceSpike.idr')
rename=blob(source,'research/DGamma/CP5ConfluenceRenamingCompositionSpike.idr')
a=local.index(b'0 adjacentSwapSuffixSpike :')
b=b'0 operationalAdjacentBlockSwapSpike :'
c=b'record ReplayedCanonicalEndpointBridge\n'
regions={'adjacentSwapSuffixSpike':local[a:a+1470],
         'O19Body':b+cross.split(b,1)[1].split(b'\n\n',1)[0],
         'ReplayedCanonicalEndpointBridge':c+rename.split(c,1)[1].split(b'\n\n||| Record-style compatibility eliminator',1)[0]}
for key,data in regions.items(): assert dict(bytes=len(data),sha256=dig(data))==frozen['regions'][key]
for key,item in frozen['holeStatements'].items():
    text=blob(source,item['path']); assert item['declarationVerbatim'].encode() in text
    assert dig(item['declarationVerbatim'].encode())==item['declarationSHA256']
for p,n in summary['census'].items(): assert len(re.findall(rb'\?[a-zA-Z_]\w*',blob(source,p)))==n
assert list(summary['census'].values())==[1,2,0,0,0,1,0]
assert needs['exactUniversalProducer'] is False and [x['id'] for x in needs['entries']]==list(range(1,37))
assert summary['crossTrace']==statuses['research/DGamma/CP5ConfluenceCrossTraceSpike.idr']
print('R211 compiler-free PASS:',len(nodes),'paths;',len(ledger),'native records;',len(hashes),'archive members;',summary['sourceCommits'],'source receipts; four frozen holes')

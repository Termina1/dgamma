#!/usr/bin/env python3
"""Compiler-free mechanical checks of R208b provenance, not a proof review.
Usage: python3 -I verify-r208b.py REPO ARCHIVE MANIFEST
"""
import collections, hashlib, json, pathlib, re, subprocess, sys, tarfile

ROOT=pathlib.Path(sys.argv[1]).resolve(); archive=pathlib.Path(sys.argv[2]); manifest_path=pathlib.Path(sys.argv[3]); artifacts=manifest_path.parent
sys.dont_write_bytecode=True
sys.path.insert(0,str(ROOT/'research-tests'))
from r205_common import frozen, compiler_scopes


def sha(data): return hashlib.sha256(data).hexdigest()
def git(*args): return subprocess.check_output(['git',*args],cwd=ROOT)
def load(p): return json.loads(p.read_bytes())
def show(rev,p): return git('show',rev+':'+p)
def read(p): return (ROOT/p).read_bytes()

INCOMING='8cc93b5a19565d6c4e13841ce8fa52cfd0c4a05e'
R207SEAL='c1f99b7a82d8046158f6459678e50494e26788bf'
BLOCK='research/DGamma/CP5O20BlockResolverFrameSpike.idr'
CROSS='research/DGamma/CP5ConfluenceCrossTraceSpike.idr'
TOY='research-tests/DGamma/R193InstalledBlockResolverPositive.idr'
PROD='seeded production (package verified; not individually re-elaborated)'
POS='fresh own positive PASS'; NEG='fresh expected-negative contract PASS'
FAIL='fresh own BROKEN'; BLOCKED='blocked by untrusted/missing import'

man=load(manifest_path)
assert sha(archive.read_bytes())==man['sha256']
with tarfile.open(archive,'r:gz') as f:
    members=f.getmembers(); assert len(members)==len(man['members'])
    assert all(m.isfile() and pathlib.PurePath(m.name).name==m.name for m in members)
    data={m.name:f.extractfile(m).read() for m in members}
assert len(data)==len(members)
assert {n:dict(bytes=len(d),sha256=sha(d)) for n,d in data.items()}==man['members']

def j(n): return json.loads(data[n])
def unit(n): return j(n+'.json')
plan=j('full-validation-plan.json'); report=j('full-validation-disposition.json')
assert data['full-validation-plan.json']==(artifacts/'O6-R208b-FULL-PLAN.json').read_bytes()
assert data['full-validation-disposition.json']==(artifacts/'O6-R208b-FULL-DISPOSITION.json').read_bytes()
assert sha(data['full-controller.log'])==man['controllerLogSHA256']
source_head=plan['sourceHead']; assert source_head==report['plannedSourceHead']==man['sourceHead']
assert report['fullPlanSHA256']==sha(data['full-validation-plan.json'])
assert git('merge-base','--is-ancestor',source_head,'HEAD')==b''
assert not git('diff','--cached','--name-only')
assert not git('diff','452420c7','--','src/','dgamma.ipkg')
assert frozen()==load(ROOT/'research-tests/O6-R205-POST-FROZEN-BASELINE.json')['frozen']
assert sha(read('src/DGamma/CP3StatementChecks.idr')).startswith('4f6fee4b')
assert git('hash-object','src/DGamma/CP3.idr').decode().strip()=='eeaa70aa4414648bb2a1173d58244267997d16d7'
sevc=j('seven-census.json'); actual_counts={p:len(re.findall(rb'\?\w+',read(p))) for p in sevc['counts']}
assert actual_counts==sevc['counts'] and list(actual_counts.values())==[1,2,0,0,0,1,0]
entry=j('initial-authentication.json'); assert sha(read('dgamma.ipkg'))==entry['packageSHA']
assert len(entry['production'])==207
for d in entry['production']:
    t=d['ttc']; p=ROOT/t['path']
    assert p.stat().st_mtime_ns==t['mtimeNs'] and p.stat().st_size==t['bytes'] and sha(p.read_bytes())==t['sha']
own,foreign,unknown=compiler_scopes(); assert not own and not unknown

records=[json.loads(line) for line in data['ledger.jsonl'].splitlines()]
assert len({r['unit'] for r in records})==len(records)
for i,r in enumerate(records):
    n=r['unit']; assert r==unit(n)
    assert r['transcript'].encode()==data[n+'.log']
    assert r['streamSHA256']==sha(data[n+'.log'])
    assert r['sourceSHA256']==sha(data[n+'.source'])
    assert r['sourceManifestSHA256']==sha(data[n+'.sources.json'])
    assert r['runnerSHA256']==sha(data[n+'.runner.py']) and r['commonSHA256']==sha(data[n+'.common.py'])
    identity=r['compilerIdentity']
    assert identity['headAtStart']==r['headAtEnd'] and identity['version']=='Idris 2, version 0.8.0'
    assert int(data[n+'.pid'])==r['ownedCompilerPid']
    assert r['start']<=r.get('observedCompilerExitUTC',r['end'])<=r['end']
    if i: assert records[i-1]['end']<=r['start'], 'Main lane compiler invocations overlap'
    if r['passed']:
        assert not r['unexpectedBuilding'] and not r['resourceStopped'] and not r['interrupted']
        assert not r['targetMutationDetected'] and not r['multipleOwnedCompilers']
        assert r['maxSampleRSSKiB']<=r['rssLimitKiB']
        guard=52 if r['path'].endswith('/CP5ConfluenceLocalDiamondSpike.idr') else 48
        assert r['rssLimitKiB']==guard*1024**2
    assert r['path'] not in {d['path'] for d in entry['production']}

incoming=j('P07-revert-receipt.json'); pp=unit('P07-disposition')
assert records[0]==pp and pp['fresh'] and not pp['passed'] and pp['exit']==1
assert pp['sourceSHA256']==sha(data['P07-incoming.source'])==incoming['incomingSHA256']
assert show(INCOMING,BLOCK)==data['P07-predecessor.source'] and incoming['restoredSHA256']==sha(data['P07-predecessor.source'])
assert incoming['rawRecordSHA256']==sha(data['P07-disposition.json'])
assert sum(r['unit'].startswith('P07') for r in records)==1

receipts=[json.loads(line) for line in data['commit-receipts.jsonl'].splitlines()]
commits=git('rev-list','--reverse',INCOMING+'..'+source_head).decode().splitlines()
assert [r['afterCommit'] for r in receipts]==commits
for i,r in enumerate(receipts):
    run=unit(r['unit']); path=run['path']; rev=r['afterCommit']; parent=r['beforeCommit']
    assert parent==(commits[i-1] if i else INCOMING)==run['headAtEnd']
    assert git('rev-parse',rev+'^').decode().strip()==parent
    assert git('diff','--name-only',parent,rev).decode().splitlines()==[path]
    assert run['passed'] and run['exit']==0 and run['fresh'] and run['end']<=r['timestampUTC']
    assert r['hashes'][path]==dict(before=sha(show(parent,path)),after=sha(show(rev,path)))
    assert run['sourceSHA256']==sha(show(rev,path)) and data[run['unit']+'.source']==show(rev,path)
    assert r['noStagedFiles'] and r['frozenUnchanged'] and r['productionUnchanged'] and r['whitespaceGuard']
    assert r['guardSHA256']==sha(data['run-r208b-commit.py'])
    added=[l[1:] for l in git('diff',parent,rev,'--',path).decode().splitlines() if l.startswith('+') and not l.startswith('+++') and not l[1:].lstrip().startswith(('--','|||'))]
    assert not re.search(r'\b(?:with|let|believe_me|assert_total|assert_smaller|partial|postulate|deletionTheoremProof)\b|\?\w+','\n'.join(added))
git('diff','--check',INCOMING,source_head)

def decl(text,name):
    lines=text.splitlines()
    where=next(i for i,s in enumerate(lines) if s.strip().startswith('0 '+name+' :'))
    end=where+1
    while end<len(lines) and lines[end].startswith(' ') and not lines[end].strip().startswith('0 '): end+=1
    return re.sub(r'\s+',' ',' '.join(lines[where+1:end]).strip())

tail='record O20ExpandedBlockResolverObligation where'
text=read(BLOCK).decode(); old=show(INCOMING,BLOCK).decode()
assert text.split(tail,1)[1]==old.split(tail,1)[1]
fields=[('o20InstalledActorBodyResolver','Expanded',False),('o20WholeInstalledBlockResolver','Expanded',False),
        ('o20DisjointBlockObservedEarlierBegin','ExpandedConditional',True),('o20DisjointBlockActualEarlierBegin','ExpandedConditional',True),
        ('o20IncomparableInstalledEarlierBegin','ExpandedConditional',True)]
for base,suffix,extra in fields:
    body=decl(text,base+suffix)
    named='O20AttachedRightOwnerExclusion name key world error value right body -> '
    assert (named in body)==extra
    assert body.replace(named,'')==decl(old,base+'ExpandedObligation'),base
chains=load(ROOT/'research-tests/O6-R207-CROSSTRACE-NEEDS.json')['statements']
assert len(chains)==36 and all(read(x['path'])==show(INCOMING,x['path']) for x in chains)

nodes={n['path']:n for n in plan['nodes']}; named={n['module']:n['path'] for n in plan['nodes']}
assert len(nodes)==len(named)==plan['total']
assert sorted(nodes)==sorted(p for p in git('ls-files','src/','research/','research-tests/').decode().splitlines() if p.endswith('.idr'))
seen={}
for p,n in nodes.items():
    actual=read(p); assert actual==show(source_head,p) and sha(actual)==n['sourceSHA256']
    imports=list(dict.fromkeys(re.findall(r'^import\s+(?:public\s+)?([\w.]+)',actual.decode(),re.M)))
    assert imports==n['directImports']
    direct=[named[m] for m in imports if m in named]
    assert direct==n['projectDependencies'] and all(d in seen for d in direct)
    assert n['missingProjectImports']==[m for m in imports if m.startswith('DGamma.') and m not in named]
    seen[p]=set(direct).union(*(seen[d] for d in direct))
    assert sorted(seen[p])==n['projectTransitiveDependencies']
changed=set(plan['changedActiveSources']); assert changed==set(git('diff','--name-only',R207SEAL,source_head,'--','research/','research-tests/DGamma/').decode().splitlines())&set(nodes)
assert sorted(changed|{p for p,t in seen.items() if t&changed})==plan['changedDependentClosure']

assert report['completeInventory'] and report['count']==plan['total']
st={e['path']:e for e in report['entries']}; assert list(st)==list(nodes)
assert report['counts']==dict(collections.Counter(e['status'] for e in report['entries']))
package=report['package']; assert package==unit('VFULL-PACKAGE') and package['passed'] and package['exit']==0 and not package['buildingLines']
assert package['seededPackageNoBuilding'] and package['sourceSHA256']==plan['seededPackageSourceSHA256']
for p,e in st.items():
    n=nodes[p]; assert e['sourceSHA256']==n['sourceSHA256']
    assert e['usableAsImport']==(e['status'] in (POS,PROD))
    if e['status']==PROD:
        assert n['mode']=='production-seeded' and e['invocation']=='VFULL-PACKAGE'
    elif e['status'] in (POS,NEG,FAIL):
        r=unit(e['invocation']); assert e['recordSHA256']==sha(data[r['unit']+'.json'])
        assert r['start']>=package['observedCompilerExitUTC'] and r['headAtEnd']==source_head
        assert r['fresh'] and r['sourceSHA256']==n['sourceSHA256'] and r['buildingLines']==[n['module']+' ('+str(ROOT/p)+')']
        snapshot=j(r['unit']+'.sources.json')
        for d in n['projectTransitiveDependencies']:
            assert st[d]['usableAsImport'] and st[d]['evidenceFinishedUTC']<=r['start']
            assert snapshot[d]==nodes[d]['sourceSHA256']
        if e['status'] in (POS,NEG):
            assert r['passed'] and e['transcriptSHA256']==r['streamSHA256']
            assert e['dependencyEvidence']=={d:st[d]['invocation'] for d in n['projectTransitiveDependencies']}
        if e['status']==POS: assert r['exit']==0 and not r['expectedDiagnostic'] and e['targetTTC']==r['targetTTC']
        elif e['status']==NEG:
            c=n['negativeContract']; assert c==r['contractUsed']
            assert r['exit']==1 and c['sourceSHA256']==n['sourceSHA256']
            assert c['expectedDiagnostic'] in r['transcript'] and c['symbol'] in r['transcript']
        else: assert not r['passed'] and e['diagnostic']==r['transcript']
    elif e['status']==BLOCKED:
        bad=[d for d in n['projectDependencies'] if not st[d]['usableAsImport']]
        assert e['blockedDependencies']==bad
        assert e['rootCauses']==sorted(set(z for d in bad for z in st[d]['rootCauses'])|set(n['missingProjectImports']))

print(json.dumps(dict(assertions='PASS (mechanical; not independent proof review)',sourceHead=source_head,
                      branch=git('branch','--show-current').decode().strip(),archiveSHA256=man['sha256'],memberCount=len(data),
                      planHash=sha(data['full-validation-plan.json']),dispositionHash=sha(data['full-validation-disposition.json']),
                      fullCounts=report['counts'],CrossTrace=st[CROSS]['status'],R193=st[TOY]['status'],
                      nativeRecords=len(records),provedSourceCommits=len(commits),census=actual_counts,noOwnCompiler=True,noStagedFiles=True),indent=2))

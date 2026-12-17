#!/usr/bin/env python3
"""Check R212 source ancestry, archive, closure and native bindings without Idris."""
import collections, hashlib, json, pathlib, re, subprocess, sys, tarfile
sys.dont_write_bytecode=True
D=pathlib.Path(__file__).resolve().parent
ROOT=D.parent
if not (D/'O6-R212-SUMMARY.json').is_file():
    D=pathlib.Path('/Users/vyacheslavshebanov/Work/dgamma/research-tests'); ROOT=D.parent
sys.path.insert(0,str(D))
from r205_common import frozen
h=lambda b:hashlib.sha256(b).hexdigest()
def git(*args): return subprocess.check_output(['git',*args],cwd=ROOT)
def load(n): return json.loads((D/f'O6-R212-{n}.json').read_bytes())
s=load('SUMMARY'); m=load('ARCHIVE-MANIFEST'); p=load('CLOSURE-PLAN'); d=load('CLOSURE-DISPOSITION'); c=load('SOURCE-RECEIPTS'); needs=load('NEEDS-DISPOSITION')
entry='2c96768b7f7be541730452a6d273b898b22a8a5f'; head=s['sourceHead']
assert p['start']==s['start']==entry and p['head']==d['sourceHead']==c['sourceHead']==m['sourceHead']==head
assert d['planSHA']==h((D/'O6-R212-CLOSURE-PLAN.json').read_bytes())
assert git('diff','--name-only','452420c7',head,'--','src/','dgamma.ipkg')==b''
expected=json.loads((D/'O6-R205-POST-FROZEN-BASELINE.json').read_bytes())['frozen']
assert s['protected']==frozen()==expected
assert list(s['census'].values())==[1,2,0,0,0,1,0]
assert sum(s['census'].values())==4
for path, count in s['census'].items():
    assert len(re.findall(rb'\?[a-zA-Z_]\w*',git('show',head+':'+path)))==count
assert git('rev-parse',head+':src/DGamma/CP3.idr').decode().strip()==s['CP3']=='eeaa70aa4414648bb2a1173d58244267997d16d7'
assert h(git('show',head+':src/DGamma/CP3StatementChecks.idr'))==s['CP3StatementChecksSHA']=='4f6fee4bd1d937a7836d7ce61ed7c91e782f6ed82b3766a7164b7f4316659fab'
arch=D/'O6-R212-EVIDENCE.tar.gz'; sha=hashlib.sha256()
with arch.open('rb') as f:
    for block in iter(lambda:f.read(2*1024*1024),b''): sha.update(block)
assert sha.hexdigest()==s['archiveSHA256']==m['archiveSHA256']
with tarfile.open(arch) as t:
    names=t.getnames(); rows=m['members']; assert len(names)==m['memberCount']==len(rows)==len(set(names)) and set(names)==set(rows)
    assert not any(n.endswith(('.ttc','.ttm')) for n in names)
    for meta in t:
        data=t.extractfile(meta).read(); assert meta.isfile() and rows[meta.name]==dict(sha256=h(data),bytes=len(data)),meta.name
    def raw(n): return t.extractfile(n).read()
    assert raw('needs-disposition.json')==(D/'O6-R212-NEEDS-DISPOSITION.json').read_bytes()
    ledger=[json.loads(line) for line in raw('ledger.jsonl').splitlines()]
    by={r['unit']:r for r in ledger}; assert len(by)==len(ledger)==s['totalNative']
    assert all(a['end']<=b['start'] for a,b in zip(ledger,ledger[1:]))
    cap=collections.defaultdict(list)
    for r in ledger:
        u=r['unit']; assert json.loads(raw(u+'.json'))==r
        for k, ext in [('streamSHA256','.log'),('sourceSHA256','.source'),('importPinsSHA256','.imports.json'),('sourceManifestSHA256','.sources.json')]:
            if r[k] is not None: assert h(raw(u+ext))==r[k],(u,k)
        assert r['compilerIdentity']['seedSupport']==s['supportSolutionSeed']
        assert r['rssLimitKiB']==(52 if r['path'].endswith('/CP5ConfluenceLocalDiamondSpike.idr') else 48)*1024*1024
        assert not r['unexpectedBuilding'] and not r['targetMutationDetected'] and not r['multipleOwnedCompilers']
        if r['resourceStopped']: assert not r['passed'] and r['maxSampleRSSKiB']>r['rssLimitKiB']
        if r['passed']:
            assert r['fresh'] and r['targetTTCFreshStamp'] and not r['interrupted']
            if r['expectedDiagnostic']:
                assert r['exit']==1 and r['expectedDiagnostic'] in r['transcript'] and r['symbol'] in r['transcript']
            else:
                assert r['exit']==0 and not re.search(r'(?im)Error:|TTC File Write Error|internal error',r['transcript'])
                assert r['path']=='package' or r['targetTTC']['bytes']>0
        q=re.fullmatch(r'([FIXUL]\d+)-(\d+)',u)
        if q: cap[q[1]].append(r)
    for k,outcomes in cap.items():
        assert 1<=int(k[1:])<=(18 if k[0]=='L' else 26)
        assert len(outcomes)<=3 and len({r['sourceSHA256'] for r in outcomes})==len(outcomes)
    if 'F18Prime-1' in by:
        authorization=json.loads(raw('F18-PRIME-AUTHORIZATION.json'))
        original=raw('F18-3.source'); prime=raw('F18Prime-1.source')
        assert h(original)==authorization['originalFailedSnapshotSHA256']==authorization['reversedSHA256']
        before=git('show',authorization['head']+':'+authorization['path'])
        base=git('show',authorization['originalHead']+':'+authorization['path'])
        assert before.startswith(base); extra=before[len(base):]
        anchor=b'\n||| Derive protocol discipline without forcing a single dozen-head dependent'
        i=original.index(anchor)
        assert prime==original[:i]+extra+original[i:].replace(authorization['lexicalBefore'].encode(),authorization['lexicalAfter'].encode())
        assert h(prime)==authorization['primeSHA256']!=h(original) and not any(r['passed'] for r in cap['F18'])
    base=json.loads((D/'O6-R211-FULL-DISPOSITION.json').read_bytes()); prev={e['path']:e for e in base['entries']}
    assert p['inheritedReportSHA256']==h((D/'O6-R211-FULL-DISPOSITION.json').read_bytes())
    nodes={n['path']:n for n in p['nodes']}; modules={n['module']:n['path'] for n in p['nodes']}; assert len(nodes)==len(modules)==p['allPaths']
    actual={x for x in git('ls-tree','-r','--name-only',head).decode().splitlines() if x.endswith('.idr')}
    assert actual==set(nodes)
    changed={x for x in git('diff','--name-only',entry,head).decode().splitlines() if x.endswith('.idr')}; assert changed==set(p['changed'])
    trans={}
    for path,n in nodes.items():
        data=git('show',head+':'+path); assert h(data)==n['sourceSHA256']
        imports=list(dict.fromkeys(re.findall(r'^import\s+(?:public\s+)?([\w.]+)',data.decode(),re.M)))
        assert imports==n['imports'] and [modules[x] for x in imports if x in modules]==n['direct']
        assert [x for x in imports if x.startswith('DGamma.') and x not in modules]==n['missingProjectImports']
        trans[path]=set(n['direct']).union(*(trans[x] for x in n['direct'])); assert sorted(trans[path])==n['transitive']
        if path not in changed: assert prev[path]['sourceSHA256']==n['sourceSHA256']
    assert p['edges']==sum(len(n['direct']) for n in nodes.values())
    assert [path for path in nodes if path in changed or trans[path]&changed]==p['closure']
    status={e['path']:e for e in d['entries']}; assert list(status)==p['closure']
    for path,e in status.items():
        if 'invocation' not in e: assert not e['usableAsImport'] and (e['bad'] or e['missing']); continue
        u=e['invocation']; r=by[u]; assert e['recordSHA256']==h(raw(u+'.json')) and e['sourceSHA256']==r['sourceSHA256']==nodes[path]['sourceSHA256']
        assert r['buildingLines']==[nodes[path]['module']+' ('+str(ROOT/path)+')']
        pins=json.loads(raw(u+'.imports.json')); assert set(pins)==trans[path]
        for dep,item in pins.items():
            expected=status.get(dep) or prev[dep]
            assert expected['usableAsImport'] and item['evidence']==expected['invocation']
            assert item['evidenceFinishedUTC']==expected['evidenceFinishedUTC']<=r['start']
            assert item['sha']==nodes[dep]['sourceSHA256'] and item['pin']==(expected.get('targetTTC') or expected.get('seedTTC') or expected.get('TTC'))
    r=by[d['package']['unit']]; assert r['passed'] and r['exit']==0 and r['buildingLines']==[] and d['package']['productionSeeds']==207
    commit_list=c['commits']; assert len(commit_list)==len(git('rev-list',entry+'..'+head).splitlines())
    parent=entry
    for item in commit_list:
        commit=item['afterCommit']; assert item['beforeCommit']==parent==git('rev-parse',commit+'^').decode().strip()
        assert set(item['hashes'])==set(git('diff','--name-only',parent,commit).decode().splitlines())
        for q,pins in item['hashes'].items(): assert h(git('show',commit+':'+q))==pins['after']
        if item['unit']!='ARTIFACT':
            u=item['unit']; r=by[u]; assert r['passed'] and r['exit']==0 and r['headAtEnd']==r['compilerIdentity']['headAtStart']==parent
            q=r['path']; assert list(item['hashes'])==[q] and h(raw(u+'.source'))==h(git('show',commit+':'+q))
        parent=commit
    assert parent==head
    for origin in c['declarationOrigins']:
        r=by[origin['unit']]; assert origin['recordSHA256']==h(raw(origin['unit']+'.json')) and r['sourceSHA256']==origin['sourceSHA256']
        text=git('show',origin['commit']+':'+origin['path']).decode().splitlines()[origin['declarationLine']-1]
        assert re.search(r'\b'+re.escape(origin['name'])+r'\b',text)
prior=json.loads((D/'O6-R207-CROSSTRACE-NEEDS.json').read_bytes())['statements']
assert len(needs['entries'])==len(prior)==36 and not needs['exactUniversalProducer']
for before, after in zip(prior,needs['entries']):
    assert before['name']==after['name'] and h(before['baselineStatement'].encode())==after['archivedStatementSHA']
print(f'R212 verification PASS: {len(ledger)} native records, {len(c["declarationOrigins"])} proof bindings, {len(names)} archive members, {len(nodes)} source paths / {p["edges"]} direct imports, closure {len(status)}, 207 production seeds, four unchanged frozen holes.')

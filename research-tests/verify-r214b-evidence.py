#!/usr/bin/env python3
"""Compiler-free R214b verification from git objects and the evidence archive."""
import collections, hashlib, json, pathlib, re, subprocess, sys, tarfile, textwrap
sys.dont_write_bytecode=True
D=pathlib.Path(sys.argv[1]).resolve() if len(sys.argv)>1 else pathlib.Path(__file__).resolve().parent
ROOT=pathlib.Path(subprocess.check_output(['git','rev-parse','--show-toplevel'],text=True).strip())
SUPPORT='0572d487cd7d341c091a94b5fa1d6d6685eade50c2b618f38ffc19fca7dce340'
S_MTIME=1788997534601237763
START='06cd14f92f21c517108481a638e2ae423ec68505'
HELD='08a9940e4212009189d6a01cbfb0a881f33e0612'
SRC='592d8801ad50d7638f9a37e467500ea036313d61'
CROSS='research/DGamma/CP5ConfluenceCrossTraceSpike.idr'
NEW='research-tests/DGamma/R214bPairClosed.idr'
OBS='research-tests/DGamma/R214PairObstruction.idr'
RUN='research-tests/DGamma/R214PairRuntime.idr'
h=lambda x: hashlib.sha256(x).hexdigest()
def file_hash(p):
    with p.open('rb') as f: return hashlib.file_digest(f,'sha256').hexdigest()
def git(*args): return subprocess.check_output(['git',*args],cwd=ROOT)
def tree(hd,p): return git('show',hd+':'+p)
def js(n): return json.loads((D/('O6-R214b-'+n+'.json')).read_bytes())
s=js('SUMMARY'); m=js('ARCHIVE-MANIFEST'); ac=D/'O6-R214b-EVIDENCE.tar.gz'
assert s['proofSourceHead']==m['proofSourceHead']==SRC and s['heldCheckpoint']==HELD and s['lastAcceptedMainSeal']==START
assert s['archiveSHA256']==m['archiveSHA256']==file_hash(ac) and s['archiveBytes']==m['archiveBytes']==ac.stat().st_size
assert git('diff','--name-only','452420c7',SRC,'--','src/','dgamma.ipkg')==b''
assert git('diff','--name-only',HELD,SRC)==(NEW+'\n').encode()
assert git('rev-parse',SRC+':src/DGamma/CP3.idr').decode().strip()=='eeaa70aa4414648bb2a1173d58244267997d16d7'
assert h(tree(SRC,'src/DGamma/CP3StatementChecks.idr'))=='4f6fee4bd1d937a7836d7ce61ed7c91e782f6ed82b3766a7164b7f4316659fab'
freeze=json.loads(tree(SRC,'research-tests/O6-R205-POST-FROZEN-BASELINE.json'))['frozen']
for p,expected in freeze['protectedModuleHashes'].items(): assert h(tree(SRC,p))==expected
for n,r in freeze['holeStatements'].items(): assert r['declarationVerbatim'].encode() in tree(SRC,r['path'])
assert list(s['sevenCensus'].values())==[1,2,0,0,0,1,0]
for p,n in s['sevenCensus'].items(): assert len(re.findall(rb'\?[a-zA-Z_]\w*',tree(SRC,p)))==n
assert s['supportSolutionBefore']==s['supportSolutionAfter']
assert s['supportSolutionAfter']['sha']==SUPPORT and s['supportSolutionAfter']['mtimeNs']==S_MTIME
with tarfile.open(ac) as tar:
    names=tar.getnames(); rows=m['members']; assert len(names)==m['memberCount']==len(set(names))==len(rows) and set(names)==set(rows)
    assert not any(n.endswith(('.ttc','.ttm','.pyc')) for n in names)
    blobs={}
    for meta in tar:
        data=tar.extractfile(meta).read(); assert meta.isfile() and rows[meta.name]==dict(sha256=h(data),bytes=len(data)),meta.name
        blobs[meta.name]=data
raw=blobs.__getitem__
eta=lambda n:json.loads(raw(n))
for path,name in [('full-validation-plan.json','FULL-PLAN'),('full-validation-disposition.json','FULL-DISPOSITION'),('recovery.json','RECOVERY'),('standstill.json','STANDSTILL')]:
    assert raw(path)==(D/('O6-R214b-'+name+'.json')).read_bytes()
assert h(raw('full-validation-plan.json'))==s['fullPlanSHA256'] and h(raw('full-validation-disposition.json'))==s['fullDispositionSHA256']
assert b'R211 compiler-free PASS' in raw('seed-verification.txt') and b'R212 verification PASS' in raw('seed-verification.txt') and b'R213 verification PASS' in raw('seed-verification.txt')
plan=eta('full-validation-plan.json'); d=eta('full-validation-disposition.json'); auth=eta('validation-authorities.json'); recovery=eta('recovery.json'); a=eta('standstill.json')
assert plan['sourceHead']==d['plannedSourceHead']==a['sourceHead']==SRC and d['fullPlanSHA256']==h(raw('full-validation-plan.json'))
assert recovery['reconciled'] and recovery['heldSourceHead']==HELD and recovery['lastAcceptedSeal']==START
assert h(raw('validation-authorities.json'))==plan['validationAuthoritiesSHA256'] and h(raw('starter-pins.json'))==plan['starterPinsSHA256']
for f,digest in auth['sources'].items(): assert h(tree(SRC,'research-tests/'+f))==digest
for f,digest in plan['negativeAuthoritySHA256'].items(): assert h(tree(SRC,f))==digest
assert len(auth['contracts'])==51 and 'research-tests/DGamma/R179O21WrongOriginalBirthNegative.idr' in auth['contracts']
assert a['newPath']==NEW and a['newSHA256']==h(tree(SRC,NEW)) and a['newBytes']==len(tree(SRC,NEW))
assert a['oldPath']==OBS and a['oldSHA256']==h(tree(SRC,OBS))==h(tree(HELD,OBS))
ct=tree(SRC,CROSS).decode().split('0 operationalAdjacentBlockSwapSpike :\n',1)[1].split('\noperationalAdjacentBlockSwapSpike nameEq',1)[0]
expanded=a['exactClosedType']; assert expanded.encode() in tree(SRC,OBS) and expanded.encode() in tree(SRC,NEW)
assert textwrap.dedent(expanded.split('\n',1)[1][:-1])==textwrap.dedent(ct)
assert a['originalDeclaredExplicitTelescopeSHA256']==h(ct.encode()) and a['originalDeclaredExplicitTelescopeBytes']==len(ct.encode())
assert b'import DGamma.CP5ConfluenceCrossTraceSpike' not in tree(SRC,NEW)
assert b'r213PairSwap : AdjacentActorOrderSwap Nat [4,0] [0,4]' in tree(SRC,'research-tests/DGamma/R213TwoProvisionSanction.idr')
assert b'r214bPairBundle = r213PairBundleGivenIndependent r214PairIndependent' in tree(SRC,NEW) and b'r214bPairSafety = r213PairSafetyGivenIndependent r214PairIndependent' in tree(SRC,NEW)
assert b'r214bPairDeniesOperational = r214PairDeniesOperationalGivenIndependent r214PairIndependent' in tree(SRC,NEW) and b'r214bOldProducerDenied = r214OldProducerDeniedGivenIndependent r214PairIndependent' in tree(SRC,NEW)
assert b'r214PairIndependent :' in tree(SRC,RUN)

def check_ledger(prefix, proof_chain, historical=False):
    ledger=[json.loads(line) for line in raw(prefix+'ledger.jsonl').splitlines()]; by={r['unit']:r for r in ledger}
    assert len(ledger)==len(by) and all(a['end']<=b['start'] for a,b in zip(ledger,ledger[1:]))
    for r in ledger:
        u=prefix+r['unit']; assert eta(u+'.json')==r
        for k,ext in [('streamSHA256','.log'),('sourceSHA256','.source'),('importPinsSHA256','.imports.json'),('sourceManifestSHA256','.sources.json'),('runnerSHA256','.runner.py'),('commonSHA256','.common.py')]:
            if r[k] is not None: assert h(raw(u+ext))==r[k],(u,k)
        assert raw(u+'.log').decode()==r['transcript']; assert r['compilerIdentity']['version']=='Idris 2, version 0.8.0' and r['compilerIdentity']['branch']=='cp5-thm73-scoping'
        assert r['compilerIdentity']['seedSupport']['sha']==SUPPORT and r['compilerIdentity']['seedSupport']['mtimeNs']==S_MTIME
        assert r['rssLimitKiB']==(52 if r['path'].endswith('/CP5ConfluenceLocalDiamondSpike.idr') else 48)*1024**2
        if r['passed']:
            assert r['fresh'] and r['targetTTCFreshStamp'] and not any(r[k] for k in ['targetMutationDetected','productionSeedError','unexpectedBuilding','interrupted','multipleOwnedCompilers','resourceStopped','deadlineStopped'])
            if not r['expectedDiagnostic']:
                assert r['exit']==0 and not re.search(r'(?im)Error:|TTC File Write Error|internal error',r['transcript'])
                assert r['path']=='package' or r['targetTTC']['bytes']>0
            else:
                assert r['exit']==1 and r['expectedDiagnostic'] in r['transcript'] and r['symbol'] in r['transcript']
    commits=[json.loads(line) for line in raw(prefix+'commit-receipts.jsonl').splitlines()]
    assert [b['afterCommit'] for b in commits]==proof_chain
    for b in commits:
        r=by[b['unit']]; u=prefix+r['unit']; p=r['path']; q=b['afterCommit']; parent=b['beforeCommit']; assert parent==git('rev-parse',q+'^').decode().strip()==r['headAtEnd']==r['compilerIdentity']['headAtStart']
        assert r['passed'] and r['exit']==0 and list(b['hashes'])==[p] and git('diff','--name-only',parent,q)==(p+'\n').encode()
        assert tree(q,p)==raw(u+'.source') and b['hashes'][p]['after']==r['sourceSHA256']
        assert h(raw(prefix+'run-r214-commit.py'))==b['guardSHA256']
        assert len(r['buildingLines'])==1 and r['buildingLines'][0].endswith(' ('+str(ROOT/p)+')')
    return ledger,by,commits
old_chain=git('rev-list','--reverse',START+'..'+HELD).decode().splitlines(); new_chain=git('rev-list','--reverse',HELD+'..'+SRC).decode().splitlines()
assert len(old_chain)==33 and old_chain[0]==recovery['historicalGitOnlyDocCommit'] and len(new_chain)==4
assert all(not x.endswith('.idr') for x in git('diff','--name-only',START,old_chain[0]).decode().splitlines())
old,byold,cold=check_ledger('prehold/',old_chain[1:],True); new,bynew,cnew=check_ledger('',new_chain)
assert {r['unit'] for r in old if r['passed']}=={b['unit'] for b in cold}
assert len(old)==38 and len(cold)==32 and len([r for r in old if not r['passed']])==6
assert h(raw('prehold/ledger.jsonl'))==recovery['ledgerSHA256'] and h(raw('prehold/commit-receipts.jsonl'))==recovery['guardedCommitReceiptSHA256']
ob={b['unit']:b['afterCommit'] for b in cold}; assert ob['X01-1'].startswith('e6bfd788') and ob['X02-2'].startswith('d24229a4') and ob['G12-1']==HELD
assert not byold['X02-1']['passed']; assert not byold['R02-1']['passed'] and byold['R02-1']['exit']==0 and 'Error:' in byold['R02-1']['transcript']
assert len(cnew)==4 and [b['unit'] for b in cnew]==[f'A0{i}-1' for i in range(1,5)]
assert all(a['closedNative'][b['unit']]['recordSHA256']==h(raw(b['unit']+'.json')) for b in cnew)
assert [r['unit'] for r in new if r['unit'].startswith(('VFULL-','VCACHE-'))]==d['orderedInvocations'] or (not d['completeInventory'] and set(r['unit'] for r in new if r['unit'].startswith(('VFULL-','VCACHE-')))<=set(d['orderedInvocations']))

nodes={n['path']:n for n in plan['nodes']}; module={n['module']:n['path'] for n in plan['nodes']}; order=list(nodes)
assert len(nodes)==len(module)==plan['total']==593
assert set(nodes)=={p for p in git('ls-tree','-r','--name-only',SRC).decode().splitlines() if p.endswith('.idr')}
trans={}
for p,n in nodes.items():
    b=tree(SRC,p); assert n['sourceSHA256']==h(b) and n['bytes']==len(b)
    assert n['module']==re.search(rb'^module\s+([\w.]+)',b,re.M)[1].decode()
    imports=list(dict.fromkeys(re.findall(r'^import\s+(?:public\s+)?([\w.]+)',b.decode(),re.M)))
    direct=[module[i] for i in imports if i in module]; assert imports==n['directImports'] and direct==n['projectDependencies']
    assert n['negativeContract']==auth['contracts'].get(p)
    assert [i for i in imports if i.startswith('DGamma.') and i not in module]==n['missingProjectImports']==[]
    trans[p]=set(direct).union(*(trans[t] for t in direct))
    assert sorted(trans[p])==n['projectTransitiveDependencies']==plan['closureByPath'][p]
assert sum(len(n['projectDependencies']) for n in nodes.values())==plan['directEdges']==6003
entry={e['path']:e for e in d['entries']}; assert list(entry)==order[:len(entry)]
assert len(entry)==d['count'] and d['plannedCount']==len(order)
assert not d['completeInventory'] or len(entry)==len(order)
assert dict(collections.Counter(e['status'] for e in entry.values()))==s['fullCounts']==d['counts']
prod=eta('initial-authentication.json')['production']; ps={x['path']:x['ttc'] for x in prod}; assert len(ps)==207
pkg=d['package']; assert pkg==bynew['VFULL-PACKAGE'] and pkg['passed'] and pkg['exit']==0 and pkg['buildingLines']==[]
assert pkg['sourceSHA256']==plan['seededPackageSourceSHA256']==h(tree(SRC,'dgamma.ipkg'))
for p,e in entry.items():
    status=e['status']; n=nodes[p]; assert e['sourceSHA256']==n['sourceSHA256']
    deps=n['projectDependencies']; bad=[t for t in deps if not entry[t]['usableAsImport']]
    if n['mode']=='production-seeded':
        assert e['usableAsImport'] and e['seedTTC']==ps[p] and e['invocation']=='VFULL-PACKAGE'
    elif status=='blocked by untrusted/missing import':
        assert not e['usableAsImport'] and bad==e['blockedDependencies'] and bad
        assert e['rootCauses']==sorted(set(q for t in bad for q in entry[t]['rootCauses']))
        assert 'invocation' not in e
    elif status in ('fresh own positive PASS','fresh expected-negative contract PASS','fresh own BROKEN'):
        u=e['invocation']; r=bynew[u]; assert not bad and e['recordSHA256']==h(raw(u+'.json')) and r['path']==p
        assert r['headAtEnd']==r['compilerIdentity']['headAtStart']==SRC and r['sourceSHA256']==n['sourceSHA256']
        assert r['buildingLines']==[n['module']+' ('+str(ROOT/p)+')'] and r['fresh']
        pins=eta(u+'.imports.json'); assert set(pins)==trans[p]
        for t in trans[p]:
            dep=entry[t]; item=pins[t]; assert dep['usableAsImport'] and item['evidence']==dep['invocation']
            assert item['evidenceFinishedUTC']==dep['evidenceFinishedUTC']<=r['start'] and item['sha']==nodes[t]['sourceSHA256']
            assert item['pin']==(dep.get('targetTTC') or dep['seedTTC'])
        if status=='fresh own positive PASS':
            assert r['passed'] and e['usableAsImport'] and e['targetTTC']==r['targetTTC'] and e['evidenceFinishedUTC']==r['observedCompilerExitUTC'] and r['warningPolicyOK']
            if 'Warning:' in r['transcript']:
                known=auth['positiveWarningBaselines'][p+':'+n['sourceSHA256']]
                assert r['positiveWarningBaseline']==known and r['nonBuildingSHA256']==known['nonBuildingSHA256']
        elif status=='fresh expected-negative contract PASS':
            assert not e['usableAsImport'] and r['passed'] and r['exit']==1 and r['contractUsed']==n['negativeContract']==auth['contracts'][p]
            assert len(re.findall(r'^Error:',r['transcript'],re.M))==1
        else:
            assert not e['usableAsImport'] and not r['passed'] and r['exit']==1
            if e.get('knownCrossTraceMismatch'):
                assert p==CROSS and r['nonBuildingSHA256']==auth['expectedCrossTrace']['nonBuildingSHA256'] and 'right hand side of operationalAdjacentBlockSwapSpike' in r['transcript']
                assert 'LegacyActorOnly' in r['transcript']
    elif status in ('legacy not applicable; standing gate','pre-existing R137 BROKEN (record only; standing gate)','retired source; execute neither moved file nor old TTC'):
        assert not e['usableAsImport'] and 'invocation' not in e
        assert n['historicalSourceSHA256']==n['sourceSHA256']
    else:
        assert status=='unchecked at cutoff/safety stop' and not e['usableAsImport']
assert all(r['path']!='src/DGamma/CP4SupportSolution.idr' for r in old+new)
assert s['independentReview']['id']=='c244dc62' and s['independentReview']['sourceHead']==SRC and s['independentReview']['verdict']=='ACCEPT'
print(f'R214b compiler-free PASS: {len(names)} archive hashes; {len(cold)} recovered plus {len(cnew)} new source/receipt binds; {len(nodes)} tracked sources, {plan["directEdges"]} direct edges, {len(entry)} dispositions; {len(old)+len(new)} native records. FULL disposition: {d["counts"]}.')

#!/usr/bin/env python3
"""Compiler-free verification of the R216 held window and exact R216b recovery.
Usage `python3 -I verify-r216b-evidence.py [doc-directory]`; run inside dgamma.
Live validation later on changed caches is not inferred from archival receipts.
"""
import collections,functools,hashlib,io,json,pathlib,re,subprocess,sys,tarfile,tempfile
P=pathlib.Path; D=P(sys.argv[1]).resolve() if len(sys.argv)>1 else P(__file__).resolve().parent
ROOT=P(subprocess.check_output(['git','rev-parse','--show-toplevel'],text=True).strip()); PRE='O6-R216b-'
HEAD='85c33a72a0a6e6be7fa68197611d93b952ba9789'; SEAL='4d782efd9a4eca47071d9db4f0ba8e7715aa6122'
OLD='R216-held/'; NEW='R216b-recovery/'; CONT='continuation/'; M=2**20; G=2**30
ORDER=['CP5R216ReleaseOrder','CP5R216NativeReplayOrder','R216NativeReleaseFixture','CP5R216CanonicalReleaseOrder','CP5R216ForwardRelease','R216NativeAnchorPassage','R216OriginalReleaseFixture','CP5R216OriginalAnchorPipeline','CP5R216OriginalToReachedRelease']
UNAFFECTED=['V216-01','V216-02','V216-05','V216-06','V216-08','V216-11']; DEBIT=['V216-04','V216-09','V216-10','V216-14','V216-15']
BUILD=re.compile(rb'^[ \t]*\d+/\d+:[ \t]+Building[ \t]+([^\r\n]+)$',re.M)
DIAG=re.compile(rb'warning|error|exception|traceback|failed',re.I)

def sha(b): return hashlib.sha256(b).hexdigest()
def fh(p):
    with p.open('rb') as f: return hashlib.file_digest(f,'sha256').hexdigest()
def j(p): return json.loads(p.read_bytes())
def pin(b): return dict(bytes=len(b),sha256=sha(b))
def git(*args): return subprocess.check_output(['git',*args],cwd=ROOT)
def tree(p): return git('show',HEAD+':'+p)
def normalized(p): return dict(path=p.get('localPath') or p['path'],bytes=p['bytes'],mtimeNs=p['mtimeNs'],sha256=p.get('sha256') or p['sha'],header8Hex='82545432004bb478')

s=j(D/(PRE+'SUMMARY.json')); d=j(D/(PRE+'CLOSURE-DISPOSITION.json')); m=j(D/(PRE+'ARCHIVE-MANIFEST.json')); arc=D/(PRE+'EVIDENCE.tar.gz')
assert s['sourceHead']==d['sourceHead']==m['sourceHead']==HEAD and s['lastAcceptedPriorSeal']==SEAL
assert fh(arc)==m['sha256'] and arc.stat().st_size==m['bytes']
assert git('diff','--name-only','452420c7',HEAD,'--','src/','dgamma.ipkg')==b''
assert git('rev-parse',HEAD+':src/DGamma/CP3.idr').decode().strip()=='eeaa70aa4414648bb2a1173d58244267997d16d7'
assert sha(tree('src/DGamma/CP3StatementChecks.idr'))=='4f6fee4bd1d937a7836d7ce61ed7c91e782f6ed82b3766a7164b7f4316659fab'
freeze=json.loads(tree('research-tests/O6-R205-POST-FROZEN-BASELINE.json'))['frozen']
for p,h in freeze['protectedModuleHashes'].items(): assert sha(tree(p))==h
for n,r in freeze['holeStatements'].items(): assert r['declarationVerbatim'].encode() in tree(r['path'])
assert list(s['sevenCensus'].values())==[1,2,0,0,0,1,0]
for p,v in s['sevenCensus'].items(): assert len(re.findall(rb'\?[a-zA-Z_]\w*',tree(p)))==v
# Padding is intentional: it must detect an unexpected left-padded dependency.
assert BUILD.findall(b'\t 2/101: Building A (/x)\n101/101: Building B (/y)\n')==[b'A (/x)',b'B (/y)']
buf={}
with tarfile.open(arc,'r|gz') as f:
    for t in f:
        k=t.name; assert t.isfile() and k not in buf and (k.startswith(OLD) or k.startswith(NEW))
        assert not k.endswith(('.ttc','.ttm','.pyc')) and '..' not in P(k).parts
        data=f.extractfile(t).read(); assert m['members'][k]==pin(data) and t.size==len(data); buf[k]=data
assert len(buf)==m['count'] and set(buf)==set(m['members'])
assert buf[NEW+PRE+'AUDIT.md']==(D/(PRE+'AUDIT.md')).read_bytes()
assert buf[NEW+PRE+'SUMMARY.json']==(D/(PRE+'SUMMARY.json')).read_bytes()
assert buf[NEW+PRE+'CLOSURE-DISPOSITION.json']==(D/(PRE+'CLOSURE-DISPOSITION.json')).read_bytes()

def new(name): return json.loads(buf[NEW+name])

proposal=buf[OLD+'PROPOSED-EXACT-FILES.json']; assert sha(proposal)=='443c5b431f7ec645a157731da364a01231d22ef6066733181dc1eb8b1fb2a9a2'
assert sha(buf[OLD+'RECOVERY-HELD.md'])=='2e8a6804b51c8c552a94242faf7f761d69b265304f96a526daeb32edf0d992fc'
oldfiles=json.loads(proposal)['files']; assert len(oldfiles)==9
assert buf[OLD+'proposal/research-tests/O6-R216-AUDIT.md']==(D/'O6-R216-AUDIT.md').read_bytes()
with tempfile.TemporaryDirectory(prefix='r216b-offline-') as td:
    o=P(td)
    for path,v in oldfiles.items():
        b=buf[OLD+'proposal/'+path]; assert pin(b)=={k:v[k] for k in ('bytes','sha256')}; (o/P(path).name).write_bytes(b)
    v=subprocess.run([sys.executable,'-I',str(o/'verify-r216-evidence.py'),str(o)],cwd=ROOT,check=True,capture_output=True)
    assert b'97 exact source bindings; 130 native receipts; 11/15 fresh' in v.stdout
    raw={}
    with tarfile.open(fileobj=io.BytesIO((o/'O6-R216-EVIDENCE.tar.gz').read_bytes()),mode='r:gz') as w:
        for t in w:
            if t.name in ('ledger.jsonl','inherited-verification.json','validation-authorities.json','initial-authentication.json') or (t.name.startswith('V216-') and t.name.endswith(('.imports.json','.json','.log'))): raw[t.name]=w.extractfile(t).read()
    plan=j(o/'O6-R216-CLOSURE-PLAN.json'); held=j(o/'O6-R216-CLOSURE-DISPOSITION.json'); still=j(o/'O6-R216-STANDSTILL.json')
assert held['freshChangedDependentCount']==11 and not held['complete'] and len(held['deferrals'])==4
oldledger={r['unit']:r for r in map(json.loads,raw['ledger.jsonl'].splitlines())}; assert len(oldledger)==130 and sum(not x['passed'] for x in oldledger.values())==19
assert sha(buf[NEW+'initial-authentication.json'])==sha(raw['initial-authentication.json']) and sha(buf[NEW+'validation-authorities.json'])==sha(raw['validation-authorities.json'])
initial=new('initial-authentication.json'); authority=new('validation-authorities.json'); recold=new('inherited-verification.json'); orig_inherit=json.loads(raw['inherited-verification.json'])
assert {k:v for k,v in recold.items() if k!='utc'}=={k:v for k,v in orig_inherit.items() if k!='utc'}
assert orig_inherit['oldStatuses']['fresh expected-negative contract PASS']==39 and orig_inherit['oldStatuses']['fresh own BROKEN']==1 and orig_inherit['oldStatuses']['blocked by untrusted/missing import']==102
assert {'O6-R205-VALIDATION-PLAN.json','O6-R205-NEGATIVE-PREFLIGHT.json'} <= set(authority['sources'])
for p,h in authority['sources'].items(): assert sha(tree('research-tests/'+p))==h

pref=new('PREFLIGHT.json'); graph=new('SOURCE-GRAPH.json'); assert sha(buf[NEW+'PREFLIGHT.json'])==s['preflightSHA256']
assert pref['head']==pref['liveRemote']==graph['source']==HEAD and pref['ref']=='refs/heads/cp5-thm73-scoping' and pref['lastAcceptedSeal']==SEAL and pref['preflightAllNine']
assert pref['noNewProofs'] and pref['initialScopes']['mainCompilers']==pref['initialScopes']['unclassified']==0 and pref['classifier']['realPIDGroupCwdWitnesses']==2
assert pref['authorities']['frozen']==freeze and pref['authorities']['census']==s['sevenCensus']
support=pref['supportTTC']; assert support['sha']=='0572d487cd7d341c091a94b5fa1d6d6685eade50c2b618f38ffc19fca7dce340' and support['mtimeNs']==1788997534601237763
for p,h in pref['scripts'].items(): assert sha(buf[NEW+P(p).name])==h
nodes=graph['nodes']; mods={n['module']:p for p,n in nodes.items()}; assert len(mods)==len(nodes)==618
assert nodes=={r['path']:r for r in plan['nodes']} and set(nodes)=={p for p in git('ls-tree','-r','--name-only',HEAD).decode().splitlines() if p.endswith('.idr')}
for p,n in nodes.items():
    text=tree(p); assert pin(text)=={'bytes':n['bytes'],'sha256':n['sourceSHA256']}
    assert re.search(rb'^module\s+([\w.]+)',text,re.M)[1].decode()==n['module']
    imp=list(dict.fromkeys(re.findall(r'^import\s+(?:public\s+)?([\w.]+)',text.decode(),re.M))); assert n['directImports']==imp
    assert n['projectDependencies']==sorted({mods[x] for x in imp if x in mods})
assert sum(len(n['projectDependencies']) for n in nodes.values())==6368
@functools.lru_cache(None)
def trans(p): return {q for x in nodes[p]['projectDependencies'] for q in ({x}|trans(x))}
assert graph['transitiveByPath']=={p:sorted(trans(p)) for p in nodes}
roots=set(git('diff','--name-only',SEAL,HEAD).decode().splitlines()); closure=roots | {p for p in nodes if trans(p)&roots}
assert closure==roots==set(plan['dependentClosure'])==set(still['files'])==set(graph['changed']) and len(closure)==15

base=new('PREEXISTING-PINS.json'); live=new(CONT+'FINAL-LIVE-PINS.json'); assert len(base)==454 and len(live)==463
assert d['finalLivePinManifestSHA256']==sha(buf[NEW+CONT+'FINAL-LIVE-PINS.json'])
old214={r['path']:r for r in json.loads(tree('research-tests/O6-R214b-FULL-DISPOSITION.json'))['entries'] if r['usableAsImport']}
old215={r['path']:r for r in json.loads(tree('research-tests/O6-R215-CLOSURE-DISPOSITION.json'))['entries'] if r.get('TTC')}
assert len(old214)==438 and len(old215)==10 and not set(old214)&set(old215)
assert set(base)==set(old214)|set(old215)|{oldledger[u]['path'] for u in UNAFFECTED}
for p,x in old214.items():
    r=base[p]; assert r['ttc']==normalized(x.get('targetTTC') or x['seedTTC']) and r['end']==x['evidenceFinishedUTC'] and r['evidence']=='R214b:'+x['invocation']
for p,x in old215.items():
    r=base[p]; assert r['ttc']==normalized(x['TTC']) and r['end']==x['ended'] and r['evidence']=='R215:'+x['unit']
for p,r in base.items(): assert graph['sourceMtimeNs'][p]<=r['ttc']['mtimeNs'] and r['sourceSHA256']==nodes[p]['sourceSHA256']
seeds=initial['production']; package=oldledger['V216-PACKAGE']; assert len(seeds)==207 and package['passed'] and package['exit']==0 and not BUILD.search(raw['V216-PACKAGE.log'])
assert package['compilerIdentity']['seedSupport']==support and held['entries'][0]['recordSHA256']==sha(raw['V216-PACKAGE.json'])
assert len({x['path'] for x in seeds})==207
for x in seeds:
    p=x['path']; r=base[p]; assert r['evidence']=='R214b:VFULL-PACKAGE' and r['ttc']==normalized(x['ttc']) and r['sourceSHA256']==x['sha'] and r['end']<=package['start']
    assert graph['sourceMtimeNs'][p]==x['mtimeNs']
assert base['src/DGamma/CP4SupportSolution.idr']['ttc']==normalized(support) and base['src/DGamma/CP4SupportSolution.idr']['ttm']==pref['supportTTM']

held_by={e['path']:e for e in held['entries']}; rows={e['path']:e for e in d['entries']}; usable=dict(base)
assert len(rows)==len(d['entries'])==16 and rows['package']['status']=='original R216 separate seeded package, zero Building; not fresh'
assert s['inheritedUsablePins']==448 and s['originalSeeds']==207 and d['freshChangedDependentCount']==15 and d['complete']
assert d['invalidatedOriginalFreshRows']==[held_by[oldledger[u]['path']] for u in DEBIT]
closure_ends=[]
for u in UNAFFECTED:
    r=oldledger[u]; p=r['path']; b=base[p]; assert b['ttc']==normalized(r['targetTTC']) and b['end']==r['end'] and b['evidence']=='R216:'+u
    deps=json.loads(raw[u+'.imports.json']); assert set(deps)==trans(p) and not held_by[p]['usedDeferredProofSeeds']
    for q,a in deps.items():
        v=base[q]; assert v['ttc']==normalized(a['pin']) and v['sourceSHA256']==a['sha'] and v['end']==a['evidenceFinishedUTC']<=r['start']
    assert rows[p]['status']=='authenticated original R216 fresh; full transitive pins unchanged' and rows[p]['TTC']==b['ttc'] and rows[p]['recordSHA256']==sha(raw[u+'.json'])
    closure_ends.append(r['end'])
assert len(pref['jobs'])==9 and [P(x['path']).stem for x in pref['jobs']]==ORDER
first_result=new('DISPATCH-RESULT.json'); continuation_result=new(CONT+'DISPATCH-RESULT.json'); admission=new(CONT+'RESUMPTION-PREFLIGHT.json')
assert not first_result['complete'] and first_result['totalWithSixPreserved']==9 and first_result['nativeLaunched']==first_result['nativeFresh']==3
latch=first_result['halt']['capacity']; assert first_result['halt']['next']=='V216B-04' and first_result['nextNeverStarted']==[f'V216B-{i:02}' for i in range(4,10)]
assert latch['utc']==s['capacityLatchUTC'] and latch['unexplainedDropWithin120sBytes']==s['capacityLatchLossBytes']==281260032 and latch['freeBytes']==s['capacityLatchFreeBytes']==102368817152 and latch['ownAllocatedGrowthBytesObserved']==0
assert s['retainedAlreadyAdmittedV216B03'] and s['firstWindowNative']==3 and s['readmittedWindowNative']==6
pressure=new('capacity-01.json'); pb=buf[NEW+'capacity-01.samples.jsonl']; idle=list(map(json.loads,pb.splitlines()))
assert pressure==s['compilerFreePressureWindow'] and pressure['noCompiler'] and pressure['noForeignProcessInspection'] and pressure['eligibleForExplicitRuling']
assert len(idle)==pressure['samples']==160 and idle[-1]['seconds']==pressure['durationSeconds']>=120 and first_result['utc']<=pressure['start']==idle[0]['utc']<pressure['end']==idle[-1]['utc']<=admission['utc']
assert sha(pb)==pressure['samplesSHA256']==admission['pressureSHA256']=='3b2995dcd0bbed301da0eaa27c230fff4cc99ec87d0867ce6698de5e75e039c8'
assert sha(buf[NEW+'capacity-01.json'])==admission['pressureSummarySHA256'] and sha(buf[NEW+'DISPATCH-RESULT.json'])==pressure['heldDispatchSHA256']==admission['heldResultSHA256']
peak=0; losses=[]
for t in idle:
    v=t['freeBytes']; loss=max(0,peak-v); assert loss==t['lossFromPreviousPeakBytes']; losses.append(loss); peak=max(peak,v)
assert max(losses)==pressure['maxToLaterMinLossBytes']==49086464<256*M and min(x['freeBytes'] for x in idle)==pressure['minimumBytes']>=9496*M
assert admission['currentFreeBytes']>=9496*M and admission['scope']==first_result['nextNeverStarted'] and admission['recheckedPins']==457
assert sha(buf[NEW+CONT+'RUNTIME-READMISSION.txt'])==admission['approvalSHA256']==s['runtimeReadmissionSHA256']
assert sha(buf[NEW+CONT+'continue-r216b.py'])==admission['controllerSHA256'] and sha(buf[NEW+'run-r216b.py'])==admission['unchangedNativeRunnerSHA256']
assert continuation_result['complete'] and continuation_result['halt'] is None and continuation_result['nativeLaunched']==continuation_result['nativeFresh']==6 and continuation_result['totalWithPreserved']==15
first=buf[NEW+'recovery-ledger.jsonl']; second=buf[NEW+CONT+'recovery-ledger.jsonl']; assert d['recoveryLedgerSHA256']==sha(first) and d['continuationLedgerSHA256']==sha(second)
a=list(map(json.loads,first.splitlines())); b=list(map(json.loads,second.splitlines())); assert len(a)==3 and len(b)==6
ledger=a+b; total_rss=[]; total_free=[]; last=max(closure_ends); max_unexplained=0
for i,(job,r) in enumerate(zip(pref['jobs'],ledger),1):
    u=f'V216B-{i:02}'; p=job['path']; dir=(CONT if i>=4 else '')+f'native/{u}/'; oldr=oldledger[job['priorReceipt']]
    assert r==new(dir+'receipt.json') and job['unit']==r['unit']==u and r['path']==p==oldr['path']
    assert r['passed'] and not r['rejectReasons'] and r['head']==HEAD and r['nativeExit']==0 and not r['ownedSignals']
    if i==3: assert r['heldBeforeAnotherStart']==latch and r['startNativeUTC']<=latch['utc']<=r['endNativeUTC']<=first_result['utc']
    else: assert r['heldBeforeAnotherStart'] is None
    if i<=3: assert admission['preservedReceiptSHA256'][u]==sha(buf[NEW+dir+'receipt.json'])
    else: assert r['startNativeUTC']>=admission['utc']
    assert r['compilerCommand']==job['command'] and last<=r['startNativeUTC']<=r['endNativeUTC']<=r['endEvidenceUTC']; last=r['endEvidenceUTC']
    assert pref['utc']<=r['startNativeUTC']<pref['checkpointUTC'] and r['endNativeUTC']<pref['deadlineUTC']
    out=buf[NEW+dir+'stdout.raw']; err=buf[NEW+dir+'stderr.raw']; assert r['stdoutSHA256']==sha(out) and r['stderrSHA256']==sha(err) and r['stdoutBytes']==len(out) and r['stderrBytes']==len(err)==0
    expected=(job['module']+' ('+str(ROOT/p)+')').encode(); builds=BUILD.findall(out); assert builds==[expected] and r['building']==[expected.decode()] and not DIAG.search(out)
    source=buf[NEW+dir+'source']; assert source==tree(p) and pin(source)=={'bytes':r['sourceBytes'],'sha256':r['sourceSHA256']} and r['sourceSHA256']==oldr['sourceSHA256']
    assert r['sourceRestored']=={**r['sourceBefore'],'sha256':r['sourceSHA256']} and r['sourceBefore']['mtimeNs']==graph['sourceMtimeNs'][p]<r['sourceTriggerNs']
    assert r['artifactBefore']=={'.ttc':job['priorTTC'],'.ttm':job['priorTTM']} and job['priorTTC']==normalized(oldr['targetTTC'])
    newa=r['artifactAfter']; assert set(r['artifactChanges'])=={v['path'] for v in newa.values()} and newa['.ttc']['header8Hex']=='82545432004bb478'
    for ext,v in newa.items(): assert v['bytes']>0 and len(v['sha256'])==64 and v['mtimeNs']>=r['sourceTriggerNs']>r['artifactBefore'][ext]['mtimeNs']
    dep=new(dir+'imports.json'); assert r['importsSHA256']==sha(buf[NEW+dir+'imports.json']) and set(dep)==trans(p)==set(job['projectDependencies'])
    for q,v in dep.items():
        assert v==usable[q] and v['end']<=r['startNativeUTC'] and v['ttc']['mtimeNs']<=newa['.ttc']['mtimeNs'],(p,q)
    spawn=new(dir+'spawn.json'); adm=new(dir+'admission.json'); assert spawn['cwd']==str(ROOT) and spawn['pid']==spawn['group']==r['launcherPID'] and spawn['startUTC']==r['startNativeUTC']
    samples=buf[NEW+dir+'samples.jsonl']; assert r['monitorSHA256']==sha(samples)
    ss=list(map(json.loads,samples.splitlines())); assert ss and len(r['ownedNativePIDs'])==1
    assert job['minimumFreeBytes']==max(7680*M,7*G+((5*job['forecastMiB']+3)//4+128)*M)
    assert adm['capacity']['freeBytes']>=job['minimumFreeBytes'] and ss[0]['freeBytes']>=job['minimumFreeBytes']
    assert not any(t.get('ambiguities') for t in ss)
    owned=[x for t in ss for x in t.get('owned',[])]; assert len({(x['pid'],x['birth']) for x in owned})==1
    for x in owned:
        assert x['cwd']==spawn['cwd'] and x['pid']==r['ownedNativePIDs'][0] and x['pgid']==x['ppid']==spawn['group']
        assert x['argv']==' '.join(spawn['expectedNativeArgv'])
    rss=max(x['rss'] for x in owned); assert 0<rss==r['maxSampleRSSKiB']<=r['guardKiB']==48*G//1024; total_rss.append(rss)
    resource=[r['diskAtEntry'],*ss,r['diskAtExit']]; mn=min(t['freeBytes'] for t in resource); total_free.append(mn)
    assert mn>=7680*M
    unexplained=max(t['unexplainedDropWithin120sBytes'] for t in resource); max_unexplained=max(max_unexplained,unexplained)
    if i==3:
        ls=[t for t in ss if t['utc']==latch['utc']]; assert len(ls)==1 and ls[0]['artifacts']==latch['artifacts'] and unexplained>=latch['unexplainedDropWithin120sBytes']
        assert all(ls[0]['artifacts'][ext][3]==r['artifactBefore'][ext]['mtimeNs'] for ext in ('.ttc','.ttm'))
    else: assert unexplained<=256*M
    assert sum(t['ownAllocatedGrowthBytesObserved'] for t in resource)<=job['forecastMiB']*M
    assert rows[p]['status']=='fresh own positive PASS in R216b recovery' and rows[p]['recordSHA256']==sha(buf[NEW+dir+'receipt.json']) and rows[p]['TTC']==newa['.ttc']
    usable[p]=dict(evidence='R216b:'+u,end=r['endEvidenceUTC'],sourceSHA256=r['sourceSHA256'],ttc=newa['.ttc'],ttm=newa['.ttm'])
assert usable==live and set(rows)-{'package'}==closure
assert s['minimumFreeRecoveryBytes']==min(total_free) and s['maxRecoveryRSSKiB']==max(total_rss) and s['maximumUnexplainedDropWithin120sBytes']==max_unexplained
assert b'ps: process id too large' in buf[NEW+'preflight-reject-01/dispatch.raw'] and not any(k.startswith(NEW+'preflight-reject-01/') and k.endswith(('/spawn.json','/stdout.raw','/receipt.json')) for k in buf)
print(f'R216b archival PASS: {len(buf)} combined-window outer member hashes + 1571 held inner members; 97 original source bindings, 130 old native incl 19 rejects; 618 sources / 6368 direct edges, 448 inherited pins, 207 original seed only; 6 preserved + 9 fresh = 15/15 exact chronology; no new proof.')

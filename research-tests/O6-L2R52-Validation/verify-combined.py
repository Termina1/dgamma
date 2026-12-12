#!/usr/bin/env python3
"""Portable read-only A+B replay. Needs this evidence directory and a Git clone.
No historical absolute path or Idris installation required. --live checks the
quiescent original lane's current generations in addition to raw evidence.
"""
import argparse,collections,datetime,functools,hashlib,importlib.util,json,os,re,stat,subprocess,tarfile,tempfile,types
from pathlib import Path

SEAL='c8c7266ecc7162b82bba605df21da699023ad2a8'; TREE='60a3f849745323d4b50043025eba8012d09d4654'; SRC='57924eb997f896479bac9f7b39cd914d619202cd'; STREE='e93a7afa0d2081676dd8e6a7cfa6634407ed7770'
PLAN='d1b6eb58e5211b73ee8cb87cbb83c2e2480c33d94fc69b2e00f5765105dfd063'; ALED='4ad0a52ca83c240d7044774206f60192c309a955c316dcf196da1df626de2b0f'; AHOLD='e6ba6946b63b4005761e3ed3ef8820d8054b0931cfb0f32ce4c45f5219086c84'; ABYTE='af3d4621ec57c0c7242507f8ff43e8c57554c0e4000acc34b5a41ed3b187c763'; APACK='827f96ea34f50afb7239f62642c1d9a954691b0727313b2ebbe41a27ee6ea1cd'; ALAST='9ec92bad5fc0d37c23b9a31208b4ca6765a937e49ae57b57548f703514e1645e'; AVERIFY='45229b64336cbb03a0e30ad9ef25f002659f2717a4f9997250b6516e5570627e'; REVIEW='a2669b15c9b51641b0d8068a8053e167216a3730fe64e50155e99ebe0b432c69'; REVIEWDIFF='390fef86e65b85a1d45c87bd0f714261d3f34a588e61a0fc8d3e9d6011c51d1c'
TAG='L2R52b-original-D655-D811-once'; G='original-D655-D811'; CAP=64*(1<<20); H=lambda b:hashlib.sha256(b).hexdigest(); iso=lambda x:datetime.datetime.fromisoformat(x).timestamp()
def fh(p):
 with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def unique(p):
 d={}
 for k,v in p:assert k not in d;k0=k;d[k0]=v
 return d
def J(b):return json.loads(b,object_pairs_hook=unique)
def id5(p):
 s=p.lstat();assert stat.S_ISREG(s.st_mode);return [s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns,s.st_ctime_ns]
def rgit(r,*a):return subprocess.check_output(['/usr/bin/git',*a],cwd=r,env={**os.environ,'GIT_OPTIONAL_LOCKS':'0'})

def paths_ok(name):
 p=Path(name);return str(p)==name and not p.is_absolute() and '..' not in p.parts and not name.endswith(('.ttc','.ttm')) and p.parts[0]!='build'

def read_shards(e,m,root,seen):
 assert len({s['name'] for s in m['shards']})==len(m['shards']);before=len(seen);
 for pin in m['shards']:
  name=pin['name']; assert re.fullmatch(r'(?:B-)?RAW-\d\d\.tar\.gz',name); p=e/name
  assert p.is_file() and not p.is_symlink() and (p.stat().st_size,fh(p))==(pin['bytes'],pin['sha256']) and pin['bytes']<CAP
  count=0
  with tarfile.open(p,'r|gz') as t:
   for member in t:
    assert member.isfile() and re.fullmatch(r'payload/[a-f0-9]{64}',member.name)
    h=member.name.split('/')[1];assert h not in seen and member.size==m['members'][h] and member.size<CAP
    raw=t.extractfile(member).read(); assert len(raw)==member.size and H(raw)==h
    (root/h).write_bytes(raw);seen.add(h);count+=1
  assert count==pin['count']
 assert len(seen)-before==len(m['members']) and set(m['members'])<=seen

def authorize_b(get,d,dis,previous,a_rows,b_rows):
 def z(name):return get(G+'/'+name)
 a=J(z('AUTHORIZATION.json')); pp=J(z('PREFIX-PROPOSAL.json')); s=J(z('SEGMENT.json')); t=J(z('TARGET-DATES.json')); pre=J(z('PREFIX-PREFLIGHT.json')); c=J(z('CUSTODY-OWNED.json')); barrier=J(z('ACTUAL-FIRST-BARRIER.json'));r=J(z('CONTROLLER-TERMINAL.json')); w=J(z('DIRECT-CONTROLLER-WAIT.json'))
 h=H(z('AUTHORIZATION.json')); ph=H(z('PREFIX-PROPOSAL.json'))
 assert a==pp|dict(verbatim=a['verbatim'],receivedUTC=a['receivedUTC'],proposalSHA256=ph) and all(v in a['verbatim'] for v in ('APPROVED',TAG,a['scopeDirectory'],ph,PLAN,a['segmentSHA256'],a['dateManifestSHA256'],a['preflightSHA256'],'655','811','157'))
 assert (a['tag'],a['first'],a['last'],a['nativeCount'],a['targetDateCount'],a['packageSeparate'],a['once'])==(TAG,655,811,157,157,False,True) and not any(a[k] for k in ('oldOrdinalStarts','V','authorityForFull','proofDeclarations','gitWrite','sourceBytesWrite'))
 assert (a['sourceSeal'],a['cachedTracking'],a['tree'],a['source'],a['sourceTree'])==(SEAL,SEAL,TREE,SRC,STREE)
 assert (a['priorReceiptPrefix'],a['priorOutsideHoldSHA256'],a['priorPackageReceipt'],a['priorLastReceipt'],a['firstBeforeMapMustEqual'])==(ALED,AHOLD,APACK,ALAST,a_rows[-1]['cacheAfter'])
 assert H(get(previous['g']+'/CONTROLLER-TERMINAL.json'))==a['priorTerminalSHA256'] and H(get(previous['g']+'/DIRECT-CONTROLLER-WAIT.json'))==a['priorWaitSHA256']
 assert a['nativeCutoff']+300==a['checkpoint'] and a['checkpoint']+900==a['hardEnd'] and a['nativeCutoff']>d['nativeCutoff']
 for key,actual in [('fullPlan','FULL-PLAN.json'),('segment',G+'/SEGMENT.json'),('dateManifest',G+'/TARGET-DATES.json'),('preflight',G+'/PREFIX-PREFLIGHT.json'),('entryReadback','B/ENTRY-READBACK.json'),('rehearsal','B/SMOKE-RESULT.json'),('independentGraph','B/INDEPENDENT-GRAPH.log'),('scopeIndependent','B/INDEPENDENT-SCOPE.json')]:assert H(get(actual))==a[key+'SHA256']
 tools=pre['currentTools']; check=J(get('B/SMOKE-RESULT.json')); assert pre['assets']==d['assetPins']|tools and len(pre['assets'])==77 and check['passed'] and (check['first'],check['last'],check['compilerStarts'])==(655,811,0)
 for full,meta in tools.items():
  n=Path(full).name;assert H(get('B/'+n))==meta['sha256'] and (n.startswith('ENTRY.') or check['toolPins'][n]==meta['sha256'])
 j=d['runOrder'][654:];dates=[{v:x[v] for v in ('unit','ordinal','path','sourceSHA256','initialCachePair')}|dict(sourceIdentity=d['inventory'][x['path']]['sourceIdentity']) for x in j]
 assert t==dict(dated=dates,negativeWithoutDate=[],packageNoDate=False) and (s['tag'],s['first'],s['last'],s['packageSeparate'])==(TAG,655,811,False) and s['units']==[x['unit'] for x in j] and s['selectedWallCostSeconds']==round(sum(x['estimatedSeconds'] for x in j),3)==4336.3
 assert s['runRows']==[{k:x[k] for k in ('unit','ordinal','path','planned','rssGiB','estimatedSeconds','wallBudgetSeconds')} for x in j] and collections.Counter(x['rssGiB'] for x in j)=={48:156,18:1}
 assert c['env']==pre['env']==d['env'] and c['cwd']==pre['cwd'] and c['grantAuthority']==h and c['prefixProposal']==ph and c['pid']==c['detachedGroup']==c['session']
 assert c['argv']==[h if s=='<exact authority SHA256>' else s for s in pre['commandRecipe']] and c['argv']==check['exactRealControllerRecipe'][:-1]+[h] and c['argv'][-2]==a['scopeDirectory']
 assert a['receivedUTC']<=c['beforePopenUTC']<=c['utc']<=barrier['utc']<=r['utc']<=w['utc'] and previous['wait']['utc']<c['beforePopenUTC'] and iso(w['utc'])<a['hardEnd']
 assert barrier['authority']==h and barrier['quoteSeconds']==4336.3 and barrier['remainingSeconds']>4336.3+s['initialAdmitOverheadMarginSeconds'] and min(barrier['freeBytes'].values())>=7*(1<<30)
 assert r['authority']==h and (r['first'],r['last'],r['controllerPID'],r['selected'])==(655,811,c['pid'],157) and r['priorLedgerSHA256']==ALED and r['packagePassed'] and r['checkpoints']=={k:a[k] for k in ('nativeCutoff','checkpoint','hardEnd')}
 assert w['terminalSHA256']==H(z('CONTROLLER-TERMINAL.json')) and w['custodySHA256']==H(z('CUSTODY-OWNED.json')) and w['stdoutSHA256']==H(z('CONTROLLER.log')) and w['approvalSHA256']==h and w['knownDirectWait'] and w['ownControllerGroupDrained'] and w['pid']==c['pid'] and w['launcherPID']==c['parent'] and w['probeProblem'] is None
 assert H(get('B/NATIVE-LEDGER.jsonl'))==dis['suffixLedgerSHA256']==r['suffixLedgerSHA256'] and H(get('NATIVE-LEDGER.jsonl'))==r['ledgerEndSHA256']==dis['ledgerSHA256']
 passed=sum(x['passed'] is True for x in b_rows); assert r['qualified']==passed and (r['completedWholeSegment']==r['fullComplete']==(passed==157 and not r['failure'])) and (w['directWaitExit']==0)==r['completedWholeSegment'];
 assert (dis['completedPrefix'],dis['ledgerRows'],dis['packageQualified'])==(654+passed,len(a_rows)+len(b_rows),True)
 for prev,u in zip([a_rows[-1],*b_rows],b_rows,strict=False):
  if not u['passed']:break
  uid=u['unit']; get_u=lambda s:get(uid+s); p=J(get_u('.prespawn.json')); m=J(get_u('.primary.json')); applied=J(get_u('.date-applied.json')); dj=J(get_u('.mtime-trigger.json')); rr=J(get_u('.receipt.json'))
  assert (p['scope'],p['env'],p['previousPassedReceipt'],p['previousAfterRawSHA256'],p['dateApplied'])==(TAG,d['env'],prev['receipt'],prev['cacheAfter']['rawSHA256'],H(get_u('.date-applied.json')))
  assert (applied['unit'],applied['path'],applied['sha256'],applied['authority'],applied['atimeNs'],applied['mtimeNs'],applied['triggerJournalSHA256'])==(uid,u['path'],dj['sourceSHA256'],h,dj['originalAtimeNs'],dj['triggerMtimeNs'],H(get_u('.mtime-trigger.json')))
  assert (rr['exit'],m['exit'],rr['status'],u['status'])==(0,0,'fresh own positive PASS','fresh own positive PASS') and dj['capturedUTC']<=applied['utc']<=p['utc']<=m['startUTC'] and m['endNs']<=a['nativeCutoff']*10**9
 return dict(g=G,hash=h,dates={i['unit']:i for i in dates},f=655,l=811,n=passed,c=c,terminal=r,wait=w)

def verify(e,repo,native_live=False):
 e=e.resolve(strict=True);repo=repo.resolve(strict=True); import_file=e/'verify.py'; raw=import_file.read_bytes();assert H(raw)==AVERIFY; v=types.ModuleType('r52_original_a_verifier');exec(compile(raw,'A/verify.py','exec'),v.__dict__)
 ma=J((e/'PORTABLE-MANIFEST.json').read_bytes()); mb=J((e/'B-PORTABLE-MANIFEST.json').read_bytes()); ad=J((e/'DISPOSITION.json').read_bytes()); ds=J((e/'COMBINED-DISPOSITION.json').read_bytes()); a_raw=None
 assert len(ma['shards'])==16 and (len(ma['members']),len(ma['logical']))==(8142,9503) and not (set(ma['members']) & set(mb['members']))
 with tempfile.TemporaryDirectory(prefix='r52-combined-replay-') as td:
  root=Path(td);seen=set();read_shards(e,ma,root,seen);read_shards(e,mb,root,seen)
  assert seen==set(ma['members'])|set(mb['members']) and not set(ma['logical'])&set(mb['logical']);sizes=ma['members']|mb['members'];logical=ma['logical']|mb['logical']
  assert {x['sha256'] for x in logical.values()}==seen and all(paths_ok(k) and x['bytes']==sizes[x['sha256']] for k,x in logical.items())
  def get_a(k):return (root/ma['logical'][k]['sha256']).read_bytes()
  def get_b(k):return (root/mb['logical'][k]['sha256']).read_bytes()
  a_raw=get_a('NATIVE-LEDGER.jsonl');b_raw=get_b('B/NATIVE-LEDGER.jsonl');combined=a_raw+b_raw
  def get(k):
   if k=='NATIVE-LEDGER.jsonl':assert get_b('COMBINED-LEDGER.jsonl')==combined;return combined
   return (root/logical[k]['sha256']).read_bytes()
  assert H(a_raw)==ALED and H(get('A-FINAL/HOLD-EXACT-BYTES.json'))==AHOLD and H(get('A-FINAL/FINAL-BYTE-PROPOSAL.json'))==ABYTE
  hold=J(get('A-FINAL/HOLD-EXACT-BYTES.json')); assert hold['status']=='OUTSIDE HOLD ONLY — NOT FULL' and ad['full'] is False and ad['completedPrefix']==654 and ad['ledgerRows']==655 and ad['freshPlusSeed']==822
  for n,pin in hold['capsuleFiles'].items():
   f=e/Path(n).name; assert f.is_file() and not f.is_symlink() and (f.stat().st_size,fh(f))==(pin['bytes'],pin['sha256'])
  for n,pin in hold['separateFixedReadbacks'].items():
   b=get('A-FINAL/'+n);assert (len(b),H(b))==(pin['bytes'],pin['sha256'])
  plan=get('FULL-PLAN.json');assert len(plan)==41107679 and H(plan)==PLAN==hold['fullPlanSHA256']; d=J(plan)
  assert rgit(repo,'rev-list','--parents','-1',SEAL).decode().split()==[SEAL,SRC] and rgit(repo,'rev-parse',SEAL+'^{tree}',SRC+'^{tree}').decode().split()==[TREE,STREE]
  assert H(get('historical/house/l2r51-review-verdict.md'))==REVIEW and H(get('B/R51-REVIEWED.diff'))==REVIEWDIFF and get('B/R51-REVIEWED.diff')==rgit(repo,'--no-pager','-c','color.ui=false','diff','--no-ext-diff','--no-renames','--binary','--abbrev=8','013a583028cee7791cea88efafc78ba16fe0887c',SRC,'--','*.idr')
  assert H(get('historical/R49a/NATIVE-LEDGER.jsonl')+get('historical/R49b/NATIVE-LEDGER.jsonl'))==d['history']['oldCombined']=='268038c7a9e166ebe77f25fa924f01a497fbab5229bfd7b697cf603752a269ad'
  v.graph(repo,d)
  assert rgit(repo,'diff','--name-only','452420c7',SEAL,'--','src/','dgamma.ipkg')==b'' and rgit(repo,'rev-parse',SEAL+':src/DGamma/CP3.idr').decode().strip()=='eeaa70aa4414648bb2a1173d58244267997d16d7'
  assert H(rgit(repo,'show',SEAL+':src/DGamma/CP3StatementChecks.idr'))=='4f6fee4bd1d937a7836d7ce61ed7c91e782f6ed82b3766a7164b7f4316659fab'
  frozen=d['frozen']; assert len(frozen['protectedModuleHashes'])==6 and len(frozen['holeStatements'])==4
  for path,h in frozen['protectedModuleHashes'].items():assert H(rgit(repo,'show',SEAL+':'+path))==h
  for h in frozen['holeStatements'].values():assert h['declarationVerbatim'].encode() in rgit(repo,'show',SEAL+':'+h['path']) and H(h['declarationVerbatim'].encode())==h['declarationSHA256']
  a_grants,cwd=v.authorized(get_a,d,ad); a_rows=list(map(J,a_raw.splitlines()));b_rows=list(map(J,b_raw.splitlines()));
  assert len(a_rows)==655 and a_rows[0]['receipt']==APACK and a_rows[-1]['receipt']==ALAST and all(r['passed'] is True for r in a_rows)
  initialMap=v.maptable(get_a('D-PACKAGE.cache.before.json.gz'),a_rows[0]['cacheBefore']); historical=d['initialHistoricalLive']; seeds=set(d['seededPackage']['allPred']); ex,=d['exactCommonSeedExceptions']; inversions=[]; comparisons=0
  assert len(historical)==979 and len(seeds)==207
  for path,pin in historical.items():
   assert v.pair(initialMap,d['inventory'][path]['module'])==pin['pair'] and pin['sourceSHA256']==d['inventory'][path]['sha'] and v.old(pin['pair'])>=d['inventory'][path]['sourceIdentity']['mtimeNs']
   for dep in d['inventory'][path]['transitive']:
    q=historical[dep]; same_seed=path in seeds and dep in seeds; assert (q['end']<=pin['end'] if same_seed else q['end']<pin['end']);comparisons+=1
    if v.new(q['pair'])>v.old(pin['pair']):
     assert same_seed and (path,dep)==(ex['path'],ex['dependency']) and pin==ex['pair'] and q==ex['dependencyPair'];inversions.append([path,dep])
  assert comparisons==142412 and inversions==[['src/DGamma/CP4DeletionIndependenceRestriction.idr','src/DGamma/CP4RecoveryModelTrace.idr']]
  assert [b['unit'] for b in b_rows]==[f'D{i}' for i in range(655,655+len(b_rows))] and len(b_rows)<=157
  assert ds['scopeDirs']==[*ad['scopeDirs'],G] and ds['cumulativeLedgerRows']==[*ad['cumulativeLedgerRows'],655+len(b_rows)]
  b_grant=authorize_b(get,d,ds,a_grants[-1],a_rows,b_rows);assert cwd==b_grant['c']['cwd']
  v.authorized=lambda *args:([*a_grants,b_grant],cwd)
  # The A authority replay used the original plan's clocks. The common raw
  # validator receives the B upper bound; enforce each earlier A bound below.
  for rr in a_rows:assert J(get(rr['unit']+'.primary.json'))['endNs']<=d['nativeCutoff']*10**9
  cap=J(get(G+'/AUTHORIZATION.json'))['nativeCutoff']; result,pins,sources=v.validate(get,d|{'nativeCutoff':cap},ds)
  assert H(combined)==ds['ledgerSHA256'] and ds['full']==(result['completedOriginal']==811)
  records=a_rows+b_rows; starts=[x for x in records if x['didSpawn']]; complete_maps=sum(sum(x[k] is not None for k in ('cacheBefore','cacheAfter')) for x in starts); total_attempts=0;total_samples=0;exits=collections.Counter();rssgap=0;elapsed=0
  for row in starts:
   u=row['unit']; j=J(get(u+'.primary.json'));assert j['knownDirectWait'] and j['ownGroupDrained'] and j['directPopenReturned'];exits[j['exit']]+=1;total_attempts+=j['sampleAttempts'];total_samples+=j['sampleCount'];rssgap=max(rssgap,j['maxGapBetweenAttemptsSeconds'] or 0);elapsed+=j['elapsedSeconds']
  if ds['full']:
   assert len(records)==len(starts)==812 and len(pins)==result['currentFreshPlusSeeds']==979 and complete_maps==1624 and not result['bad'] and all(row['passed'] for row in starts) and set(pins)=={p for p,x in d['inventory'].items() if x['planned'] in (v.POS,v.SEED)}
   assert {k:result['counts'][k] for k in ('POS','NEG','BROKEN','PACKAGE','dualRestores','warnings')}==dict(POS=772,NEG=36,BROKEN=3,PACKAGE=1,dualRestores=775,warnings=11)
   assert not any(n in logical for n in ('D-PACKAGE.date-applied.json','B/D-PACKAGE.receipt.json'))
  if native_live:
   for p,z in pins.items():
    for key,meta in zip(v.cachekeys(d['inventory'][p]['module']),z['pair'],strict=True):
     f=repo/key;assert id5(f)==meta['identity'] and fh(f)==meta['sha256'],f
   for p,x in sources.items():
    y=(repo/p).lstat(); assert (y.st_dev,y.st_ino,y.st_size,y.st_mtime_ns,y.st_ctime_ns,y.st_mode)==tuple(x[k] for k in ('dev','ino','bytes','mtimeNs','ctimeNs','mode')),p
   assert rgit(repo,'status','--porcelain=v1','--untracked-files=all')==b'' and rgit(repo,'diff','--cached','--name-only')==b'' and rgit(repo,'rev-parse','@{upstream}').decode().strip()==SEAL
   head=rgit(repo,'rev-parse','HEAD').decode().strip()
   if head!=SEAL:
    assert rgit(repo,'rev-list','--parents','-1',head).decode().split()==[head,SEAL]
    assert all(p.startswith('research-tests/O6-L2R52-Validation/') for p in rgit(repo,'diff','--name-only',SEAL,head).decode().splitlines())
  return result|dict(full=ds['full'],AStarts=len(a_rows),BStarts=len(starts)-655,combinedStarts=len(starts),completePersistedCacheMaps=complete_maps,distinctMapGenerations=len({x for row in result['rows'] for x in row['maps']}),prefixLedgerSHA256=ALED,suffixLedgerSHA256=H(b_raw),ledgerSHA256=H(combined),fullPlanSHA256=PLAN,AArchiveMembers=len(ma['members']),AArchiveAliases=len(ma['logical']),BArchiveAddedMembers=len(mb['members']),BArchiveAddedAliases=len(mb['logical']),historicalInitialPairs=len(historical),historicalPreDAncestorComparisons=comparisons,soleHistoricalSeedInversion=inversions,archiveMembers=len(seen),archiveAliases=len(logical),exitCounts={str(k):x for k,x in exits.items()},rssSamples=total_samples,rssAttempts=total_attempts,maxRSSInterAttemptSeconds=rssgap,nativeSeconds=elapsed,directScopeWaits=[dict(scope=g['g'],known=True,drained=True,exit=g['wait']['directWaitExit'],terminal=g['wait']['terminalSHA256'],wait=g['wait']['utc']) for g in [*a_grants,b_grant]],signedBytesHistoricalAHold=AHOLD)

if __name__=='__main__':
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('evidence',type=Path);p.add_argument('--repo',type=Path,required=True);p.add_argument('--live',action='store_true'); a=p.parse_args();print(json.dumps(verify(a.evidence,a.repo,a.live),indent=2,sort_keys=True))

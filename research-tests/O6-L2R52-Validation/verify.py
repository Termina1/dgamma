#!/usr/bin/env python3
"""Read-only L2R52 portable verifier (Python 3.11+); no Idris/build imports.
Verifies content-addressed TAR shards and each persisted full before/after map.
Use --live only in the original lane, while its immutable checkout is quiescent.
"""
import argparse,collections,functools,gzip,hashlib,io,json,os,re,stat,subprocess,tarfile,tempfile
from pathlib import Path
H=lambda b:hashlib.sha256(b).hexdigest()
POS='fresh own positive PASS';NEG='fresh expected-negative contract PASS';BROKEN='fresh own BROKEN'; SEED='seeded production (package verified; not individually re-elaborated)';PKG='dgamma.ipkg'
BUILD=re.compile(rb'^[ \t]*(?:\d+/[ \t]*\d+:[ \t]*)?Building\b[ \t]+([^\r\n]+)\r?\n?',re.M)
FATAL=re.compile(rb'\binternal(?: compiler)? error\b|(?:TTC|TTM) File Write Error|\bFile Write Error\b|Unable to write[^\n]*\.(?:ttc|ttm)|out of memory|fatal error|uncaught exception|segmentation fault',re.I)
MOD=re.compile(rb'^module[ \t]+([\w.]+)',re.M);IMP=re.compile(rb'^import[ \t]+(?:public[ \t]+)?([\w.]+)',re.M)
def fh(f):
 with f.open('rb') as s:return hashlib.file_digest(s,'sha256').hexdigest()
def unique(kv):
 o={}
 for k,v in kv:assert k not in o,k;o[k]=v
 return o
def J(b):return json.loads(b,object_pairs_hook=unique)
def canonical(o):return json.dumps(o,ensure_ascii=True,sort_keys=True,separators=(',',':')).encode()+b'\n'
def iof(x):return x['identity'][3]
def old(p):return min(map(iof,p))
def new(p):return max(map(iof,p))
def pair(b,mod):
 return [None if (v:=b.get(k)) is None else dict(identity=v[0][:5],sha256=v[1]) for k in cachekeys(mod)]
def cachekeys(mod):return [f'build/ttc/2025081600/{mod.replace(".","/")}{s}' for s in ('.ttc','.ttm')]
def maptable(b,pin):
 assert (len(b),H(b))==(pin['bytes'],pin['sha256']); x=gzip.decompress(b); assert (len(x),H(x))==(pin['rawBytes'],pin['rawSHA256']); d=J(x);assert len(d)==pin['entries'] and canonical(d)==x and 'build' in d
 for k,(a,c) in d.items():
  p=Path(k); assert p.parts[0]=='build' and '..' not in p.parts and len(a)==11 and all(isinstance(z,int) for z in a) and (len(p.parts)==1 or str(p.parent) in d)
  if len(p.parts)>1:assert stat.S_ISDIR(d[str(p.parent)][0][5])
  if stat.S_ISDIR(a[5]):assert c is None
  elif stat.S_ISREG(a[5]):assert isinstance(c,str) and re.fullmatch('[a-f0-9]{64}',c)
  else:assert stat.S_ISLNK(a[5]) and list(c)==['symlink']
 return d

def scans(before,after,owned):
 add=sorted(after.keys()-before.keys());delete=sorted(before.keys()-after.keys()); changes=sorted(k for k in set(before)&set(after) if before[k]!=after[k]); parents=set(str(Path(p).parent) for p in owned); actual=sorted(parents&set(changes));assert not add and not delete and set(changes)==set(owned)|set(actual)
 for p in actual:
  x,y=before[p],after[p]; assert stat.S_ISDIR(x[0][5]) and x[1] is None and y[1] is None and all(x[0][i]==y[0][i] for i in [0,1,5,6,7,8,9,10])
 return dict(added=add,deleted=delete,changed=changes,directOwnDirectories=actual,passExact=True)

def git(repo,*words,input=None):return subprocess.check_output(['/usr/bin/git',*words],input=input,cwd=repo,env={**os.environ,'GIT_OPTIONAL_LOCKS':'0'})

def graph(repo,d):
 seal=d['sourceSeal']; iv=d['inventory']; table={}
 for row in git(repo,'ls-tree','-r','-z',seal).split(b'\0'):
  if row and (row.endswith(b'.idr') or row.endswith(b'\tdgamma.ipkg')):
   info,p=row.split(b'\t'); mode,typ,obj=info.split(); assert mode==b'100644' and typ==b'blob';table[p.decode()]=obj
 assert len(iv)==1170 and set(table)==set(iv)|{PKG}
 inp=io.BytesIO(git(repo,'cat-file','--batch',input=b''.join(obj+b'\n' for obj in table.values()))); src={}
 for p,obj in table.items():
  oid,t,n=inp.readline().split(); assert (oid,t)==(obj,b'blob'); b=inp.read(int(n));assert inp.read(1)==b'\n';assert H(b)==(d['seededPackage'] if p==PKG else iv[p])['sourceSHA256' if p==PKG else 'sha']
  if p==PKG:continue
  m,=MOD.findall(b); assert iv[p]['module']==m.decode() and iv[p]['gitBlob']==obj.decode(); src[p]=(m,set(IMP.findall(b)))
 assert inp.read()==b''; name={m:p for p,(m,_) in src.items()};assert len(name)==1170
 direct={p:{name[m] for m in ss if m in name} for p,(_,ss) in src.items()}; assert sum(map(len,direct.values()))==14481
 @functools.lru_cache(None)
 def cl(p):return direct[p]|set().union(*(cl(k) for k in direct[p]))
 rev=collections.defaultdict(list);revcl=collections.defaultdict(list)
 for p in iv:
  assert (set(iv[p]['dependencies']),set(iv[p]['transitive']))==(direct[p],cl(p));assert not p in cl(p)
  for k in direct[p]:rev[k].append(p)
  for k in cl(p):revcl[k].append(p)
 for p in iv:assert (iv[p]['reverseDirect'],iv[p]['reverseTransitive'])==(sorted(rev[p]),sorted(revcl[p]))
 assert set(d['runOrder'][i]['path'] for i in range(811))=={p for p,v in iv.items() if v['planned'] in (POS,NEG,BROKEN)} and sum(j['force'] for j in d['runOrder'])==775
 done=set(d['seededPackage']['allPred']); assert len(done)==207 and done=={p for p in iv if p.startswith('src/')}
 for i,j in enumerate(d['runOrder'],1):
  p=j['path'];c=iv[p]['planned']; assert (j['ordinal'],j['unit'],j['planned'],j['force'],j['sourceSHA256'])==(i,f'D{i}',c,c!=NEG,iv[p]['sha']) and set(j['allPred'])==cl(p)<=done and p not in done and not p.startswith('src/')
  if c==POS:done.add(p)
 assert len(done)==979 and d['census']==[1,2,0,0,0,1,0]


def authorized(get,d,dis):
 rs=[]; old=None; last=0; cwd=None
 for g in dis['scopeDirs']:
  def z(n):return get(f'{g}/{n}')
  a=J(z('AUTHORIZATION.json')); p=J(z('PREFIX-PROPOSAL.json')); s=J(z('SEGMENT.json')); t=J(z('TARGET-DATES.json')); pre=J(z('PREFIX-PREFLIGHT.json')); c=J(z('CUSTODY-OWNED.json'));r=J(z('CONTROLLER-TERMINAL.json'));w=J(z('DIRECT-CONTROLLER-WAIT.json'))
  h=H(z('AUTHORIZATION.json')); assert a==p|dict(verbatim=a['verbatim'],receivedUTC=a['receivedUTC'],proposalSHA256=H(z('PREFIX-PROPOSAL.json'))) and a['once'] and not a['V'] and not a['authorityForFull'] and not a['proofDeclarations'] and not a['oldOrdinalStarts']
  f,l=a['first'],a['last']; assert f==last+1 and f<=l and a['packageSeparate']==(f==1) and a['priorReceiptPrefix']==old
  assert a['fullPlanSHA256']==H(get('FULL-PLAN.json')) and a['segmentSHA256']==H(z('SEGMENT.json')) and a['dateManifestSHA256']==H(z('TARGET-DATES.json')) and a['preflightSHA256']==H(z('PREFIX-PREFLIGHT.json'))
  assert a['rehearsalSHA256']==H(get('SMOKE-RESULT.json')) and a['independentGraphSHA256']==H(get('INDEPENDENT-GRAPH.log'))
  assert (a['sourceSeal'],a['cachedTracking'],a['tree'],a['nativeCutoff'],a['checkpoint'],a['hardEnd'])==(d['sourceSeal'],d['cachedTracking'],d['tree'],d['nativeCutoff'],d['checkpoint'],d['hardEnd'])
  jobs=([d['seededPackage']] if f==1 else [])+d['runOrder'][f-1:l]; assert s['units']==[j['unit'] for j in jobs] and s['selectedWallCostSeconds']==round(sum(j['estimatedSeconds'] for j in jobs),3)
  date=[{x:j[x] for x in ('unit','ordinal','path','sourceSHA256','initialCachePair')}|dict(sourceIdentity=d['inventory'][j['path']]['sourceIdentity']) for j in jobs if j['force']]; assert t['dated']==date and t['packageNoDate']==(f==1) and t['negativeWithoutDate']==[{x:j[x] for x in ('unit','ordinal','path','sourceSHA256')} for j in jobs if j['planned']==NEG]
  assert c['env']==pre['env']==d['env'] and (cwd is None or cwd==c['cwd']) and c['cwd']==pre['cwd'] and c['grantAuthority']==h and c['prefixProposal']==H(z('PREFIX-PROPOSAL.json'))
  cwd=c['cwd']; assert r['authority']==h and (r['first'],r['last'],r['controllerPID'])==(f,l,c['pid']) and w['terminalSHA256']==H(z('CONTROLLER-TERMINAL.json')) and w['custodySHA256']==H(z('CUSTODY-OWNED.json')) and w['stdoutSHA256']==H(z('CONTROLLER.log')) and w['approvalSHA256']==h and w['knownDirectWait'] and w['ownControllerGroupDrained'] and w['pid']==c['pid'] and w['probeProblem'] is None
  n=r['qualified'];assert 0<=n<=l-f+1 and ((r['completedWholeSegment'] and n==l-f+1 and w['directWaitExit']==0) or (not r['completedWholeSegment'] and w['directWaitExit']!=0)); old=r['ledgerEndSHA256']; last=f+n-1;rs.append(dict(g=g,hash=h,dates={j['unit']:j for j in date},f=f,l=l,n=n,c=c,terminal=r,wait=w))
 return rs,cwd

def validate(get,d,dis):
 inv=d['inventory']; jobs=[d['seededPackage'],*d['runOrder']]; rawledger=get('NATIVE-LEDGER.jsonl'); rows=list(map(J,rawledger.splitlines())); assert len(rows)==dis['ledgerRows'] and H(rawledger)==dis['ledgerSHA256']; grants,cwd=authorized(get,d,dis)
 assert all(H(b''.join(rawledger.splitlines(keepends=True)[:cum]))==gr['terminal']['ledgerEndSHA256'] for gr,cum in zip(grants,dis['cumulativeLedgerRows'],strict=True));
 every={j['unit']:g for g in grants for j in ([d['seededPackage']] if g['f']==1 else [])+d['runOrder'][g['f']-1:g['l']]}
 seeds=set(d['seededPackage']['allPred']);live={p:d['initialHistoricalLive'][p] for p in seeds}; source={p:v['sourceIdentity'] for p,v in inv.items()};source[PKG]=d['seededPackage']['sourceIdentity']; ex,=d['exactCommonSeedExceptions']; measured=collections.Counter(); peak={'kiB':0,'unit':None}; lastEnd=None; previousMap=None; packageReceipt=None; ok=[]; bad=[]; summaries=[]
 for l,j in zip(rows,jobs):
  u=j['unit'];p=j['path']; pkg=p==PKG; c=j['planned']; assert (l['unit'],l['path'],l['classification'])==(u,p,c);gr=every[u];auth=gr['hash'];
  def z(ext):return get(u+ext)
  r=J(z('.receipt.json')); assert H(z('.receipt.json'))==l['receipt'] and (r['unit'],r['ordinal'],r['path'],r['sourceSHA256'],r['authority'])==(u,j['ordinal'],p,j['sourceSHA256'],auth) and r['passed']==l['passed'] and r['didSpawn']==l['didSpawn'];
  if not l['passed']:
   bad.append(dict(unit=u,path=p,didSpawn=l['didSpawn'],error=l['error']));break
  assert not r['error'] and l['didSpawn']; m=J(z('.primary.json')); sp=J(z('.spawn.json')); pre=J(z('.preflight.json')); t=J(z('.prespawn.json')); relbuild=f'{inv[p]["module"]} ({cwd}/{p})'.encode() if not pkg else b''; assert H(z('.source'))==j['sourceSHA256']
  assert (r['preflightSHA256'],t['preflight'],r['prespawnSHA256'],sp['preSpawnTicket'],r['primarySHA256'])==(H(z('.preflight.json')),H(z('.preflight.json')),H(z('.prespawn.json')),H(z('.prespawn.json')),H(z('.primary.json')))
  assert m['constructiveAuthentication'] and m['directPopenReturned'] and m['knownDirectWait'] and m['ownGroupDrained'] and not m['signals'] and m['error'] is None and m['stopClass'] is None and m['elapsedSeconds']>=0
  assert m['construction']==sp==r['directPopen'] and (m['knownPid'],sp['pid'],sp['group'],sp['privateSession'])==(sp['pid'],)*4 and sp['constructiveAuthentication'] and sp['lane']=='lane2' and (sp['nativeDirectParentPID'],t['controllerPID'])==(gr['c']['pid'],)*2
  assert (sp['argv'],sp['cwd'],sp['env'],sp['authority'],t['authority'])==(j['argv'],cwd,d['env'],auth,auth) and (r['start'],m['startUTC'],sp['startUTC'])==(sp['startUTC'],)*3 and gr['c']['utc']<=t['utc']<=r['start']<=m['exitObservedUTC']<=m['endUTC']<=r['end']<=gr['terminal']['utc']<=gr['wait']['utc'];assert r['start']==l['start'] and r['end']==l['end'] and (lastEnd is None or lastEnd<r['start']);lastEnd=r['end'];assert m['startNs']==sp['startNs']<=m['exitObservedNs']<=m['endNs'] and m['endNs']<=d['nativeCutoff']*1_000_000_000
  assert min(t['admission']['freeBytes'].values())>=7*(1<<30) and t['admission']['remainingSeconds']>=j['estimatedSeconds']+12
  out=z('.log');err=z('.stderr');trace=z('.rss.jsonl'); assert (H(out),H(err),H(trace),len(out),len(err))==(m['rawSHA256'],m['stderrSHA256'],m['traceSHA256'],m['rawBytes'],m['stderrBytes']) and (r['streamSHA256'],r['stderrSHA256'])==(H(out),H(err)); samples=list(map(J,trace.splitlines()));times=[]; used=[];kib=[]
  for x in samples:
   at=x['sinceSpawnSeconds']; assert 0<=at<=m['elapsedSeconds'] and 0<=x['sampleSeconds']<=1 and (not times or at>times[-1]);times.append(at); total=sum(s['rssKiB'] for s in x['rows']) if x['rows'] else None;assert total==x['treeRSSKiB'];
   if total is not None:assert total<m['rssGuardKiB'];used.append(at);kib.append(total)
  assert len(samples)==m['sampleAttempts'] and len(used)==m['sampleCount'] and (max(kib) if kib else None)==m['peakSampledTreeRSSKiB'] and m['rssGuardKiB']==j['rssGiB']*(1<<20)
  assert all(q-b<=1 for b,q in zip([0,*times],[*times,m['elapsedSeconds']])) and (m['firstAttemptSeconds']==(times[0] if times else None))
  if kib and max(kib)>peak['kiB']:peak=dict(unit=u,kiB=max(kib),guardKiB=m['rssGuardKiB'])
  assert l['cacheBefore']==r['cacheBefore']==t['cacheBefore'] and l['cacheAfter']==r['cacheAfter'];before=maptable(z('.cache.before.json.gz'),t['cacheBefore']);after=maptable(z('.cache.after.json.gz'),r['cacheAfter']);assert r['cacheDelta']==scans(before,after,cachekeys(inv[p]['module']) if c==POS else [])
  if previousMap is not None:assert t['cacheBefore']['rawSHA256']==previousMap
  previousMap=r['cacheAfter']['rawSHA256']; assert pre['sourceIdentityBefore']==r['beforeSource']==source[p] and pre['initialTargetPair']==r['initialPair']==j['initialCachePair'] and pre['planSHA256']==dis['fullPlanSHA256'] and pre['argv']==j['argv'] and pre['currentPrecedentPackage']==packageReceipt
  sf=r['sourceFinalIdentity']; gen=source[p]; assert all(sf[k]==gen[k] for k in sf if k!='ctimeNs' or not j['force']);
  b=[] if pkg else pair(before,inv[p]['module']);a=[] if pkg else pair(after,inv[p]['module']);assert b==j['initialCachePair'] and a==r['observedFinalPair']; bd=BUILD.findall(out); assert not BUILD.findall(err) and not FATAL.search(BUILD.sub(b'',out)+err);body=BUILD.sub(b'',out)+err; assert H(body)==r['bodySHA256'] and [x.decode() for x in bd]==r['building']
  if j['force']:
   tr=z('.mtime-trigger.json'); dj=J(tr); assert dj==r['date'] and H(tr)==t['targetDateJournal'] and (dj['unit'],dj['ordinal'],dj['path'],dj['sourceSHA256'],dj['authorizedClock'],dj['physicalPath'])==(u,j['ordinal'],p,j['sourceSHA256'],auth,f'{cwd}/{p}') and dj['capturedUTC']<=t['utc'] and new(b)<dj['triggerMtimeNs']<=m['startNs']; assert all(dj['sourceActual'][k]==gen[k] for k in gen) and dj['sourceActual']['atimeNs']==dj['originalAtimeNs'] and gen['mtimeNs']==dj['originalMtimeNs']
   row=gr['dates'][u]; assert dict(unit=u,ordinal=j['ordinal'],path=p,sourceSHA256=j['sourceSHA256'],initialCachePair=b,sourceIdentity=gen)==row
   prior=m['endUTC'];actual=[]
   for suf,layer in (('.mtime-restore.json','native finally'),('.final-restore.json','controller finally')):
    raw=z(suf); actual.append(H(raw)); rr=J(raw); assert rr['utc']>=prior and rr['utc']<=r['end'] and rr['triggerJournalSHA256']==H(tr) and rr['layer']==layer and (rr['unit'],rr['path'],rr['sourceSHA256'],rr['sourceIdentity'])==(u,p,j['sourceSHA256'],dj['sourceActual']) and rr['restoredExactTimes']
    back=rr['afterIdentity']; assert (back['atimeNs'],back['mtimeNs'],back['ino'],back['mode'])==(dj['originalAtimeNs'],dj['originalMtimeNs'],gen['ino'],gen['mode']) and all(back[k]==gen[k] for k in gen if k!='ctimeNs');prior=rr['utc']
   assert actual==r['restores'] and all(sf[k]==back[k] for k in sf); measured['dualRestores']+=1
  else:assert t['targetDateJournal'] is None and r['date'] is None and r['restores']==[] and uid_absent(get,u,('.mtime-trigger.json','.mtime-restore.json','.final-restore.json'))
  source[p]=sf
  q=d['qualification']; w=q['warningBodies'].get(p)
  if pkg:assert (out,err,m['exit'],r['noPackageBuildWrites'])==(b'',b'',0,True) and before==after and len(j['allPred'])==207 and packageReceipt is None;packageReceipt=l['receipt']
  else:
   assert bd==[relbuild] and not (BUILD.sub(b'',out) and err) and packageReceipt is not None
   if c==POS:
    assert m['exit']==0 and b'Error:' not in body and body==(w['exactUTF8'].encode() if w else b'') and all(x and y and x['identity'][3:5]!=y['identity'][3:5] and max(m['startNs'],dj['triggerMtimeNs'])<=y['identity'][3]<=m['endNs'] for x,y in zip(b,a,strict=True)) and a==r['usableTargetPair']; measured['warnings']+=bool(w)
   elif c==NEG:
    con=q['coreAuthority'][p]['authoritativeContract']; nb=q['negativeBodies'][p];assert (m['exit'],H(body),len(body),a,b)==(1,nb['nativeBodySHA256'],nb['nativeBodyBytes'],[None,None],[None,None]) and b'Error:' in body and all(con[k].encode() in body for k in ('symbol','expectedDiagnostic')) and con['sourceSHA256']==j['sourceSHA256']
   else:
    bro=q['qualifiedBroken'][p];assert c==BROKEN and (m['exit'],body,a,b)==(1,bro['diagnostic'].encode(),bro['exclusiveUnusedPair'],bro['exclusiveUnusedPair'])
  assert (c==POS)==(r['usableTargetPair'] is not None) and not r['dependencyCacheOrSourceDrift']
  dp=pre['allDependencyPins'];assert set(dp)==set(j['allPred']) and len(dp)==r['dependencyComparisons'];counts=collections.Counter()
  lim=old(a) if c==POS else m['startNs'];
  for k in j['allPred']:
   v=live[k]; z0=v|dict(sourceIdentity=source[k],immutableSeed=bool(v.get('inherited',False)));assert dp[k]==z0 and v['sourceSHA256']==inv[k]['sha'] and v['end']<r['start'] and old(v['pair'])>=source[k]['mtimeNs'] and new(v['pair'])<=lim
   assert pair(before,inv[k]['module'])==pair(after,inv[k]['module'])==v['pair']
   for y in inv[k]['transitive']:
    z1=live[y]; seed=k in seeds and y in seeds; assert y in dp and (z1['end']<=v['end'] if seed else z1['end']<v['end']); counts['recursive']+=1;inversion=int(new(z1['pair'])>old(v['pair']));counts['exactSeedExceptions']+=inversion
    if inversion:assert seed and (k,y)==(ex['path'],ex['dependency']) and v==ex['pair'] and z1==ex['dependencyPair']
  assert dict(counts)==r['recursive']==pre['recursivePreStart']; label='PACKAGE' if pkg else 'research';measured[label+'Paired']+=len(dp);measured[label+'Recursive']+=counts['recursive'];measured[label+'ExactSeed']+=counts['exactSeedExceptions'];measured['starts']+=1;measured['peakUnknown']+=not kib;measured['POS' if c==POS else 'NEG' if c==NEG else 'BROKEN' if not pkg else 'PACKAGE']+=1
  if c==POS:live[p]=dict(invocation=u,end=r['end'],pair=a,sourceSHA256=j['sourceSHA256'])
  ok.append(u);summaries.append(dict(unit=u,path=p,receipt=l['receipt'],primary=r['primarySHA256'],authority=auth,start=r['start'],end=r['end'],seconds=r['totalElapsedSeconds'],native=m['elapsedSeconds'],peak=m['peakSampledTreeRSSKiB'],maps=[t['cacheBefore']['rawSHA256'],r['cacheAfter']['rawSHA256']],kind=c))
 totalD=len(ok)-bool(packageReceipt);assert totalD==dis['completedPrefix'] and bool(packageReceipt)==dis['packageQualified'] and tuple(ok)==tuple(['D-PACKAGE',*(f'D{i}' for i in range(1,totalD+1))]);assert dis['full'] is (totalD==811)
 return dict(completedOriginal=totalD,packageQualified=bool(packageReceipt),expectedUsableFull=979,currentFreshPlusSeeds=207+measured['POS'],standingNonimportable=191,rows=summaries,counts=dict(measured),peak=peak,bad=bad),live,source

def uid_absent(get,u,suffixes):
 for s in suffixes:
  try:get(u+s)
  except KeyError:continue
  return False
 return True


def verify(e,repo,native_live=False):
 mf=J((e/'PORTABLE-MANIFEST.json').read_bytes());dsp=J((e/'DISPOSITION.json').read_bytes())
 with tempfile.TemporaryDirectory(prefix='dgamma-r52-verify-') as td:
  root=Path(td); seen=set()
  for sh in mf['shards']:
   p=e/sh['name']; assert p.stat().st_size==sh['bytes'] and fh(p)==sh['sha256'];count=0
   with tarfile.open(p,'r|gz') as t:
    for x in t:
     assert x.isfile() and re.fullmatch('payload/[0-9a-f]{64}',x.name);h=x.name.split('/')[1];assert h not in seen and x.size==mf['members'][h] and x.size<=64*(1<<20); seen.add(h);count+=1
     b=t.extractfile(x).read(); assert len(b)==x.size and H(b)==h;(root/h).write_bytes(b)
   assert count==sh['count']
  assert seen==set(mf['members'])=={x['sha256'] for x in mf['logical'].values()};
  def get(n):
   z=mf['logical'][n];return (root/z['sha256']).read_bytes()
  assert all(x['bytes']==mf['members'][x['sha256']] and not n.endswith(('.ttc','.ttm')) and n[0]!='/' and '..' not in Path(n).parts for n,x in mf['logical'].items()); p=get('FULL-PLAN.json'); d=J(p);assert dsp['fullPlanSHA256']==H(p)
  assert H(get('historical/R49a/NATIVE-LEDGER.jsonl')+get('historical/R49b/NATIVE-LEDGER.jsonl'))==d['history']['oldCombined']=='268038c7a9e166ebe77f25fa924f01a497fbab5229bfd7b697cf603752a269ad'
  assert H(get('historical/house/l2r51-review-verdict.md'))==d['history']['reviewSHA256']=='a2669b15c9b51641b0d8068a8053e167216a3730fe64e50155e99ebe0b432c69'
  assert H(get('historical/R51/FINAL-BYTE-PROPOSAL.json'))=='30cf51d14af20b05c3163a99e0c33a688be32f21e352958baa16a07e06a6394d' and H(get('historical/R51/SEAL-READBACK.json'))=='f5f705d4d67add3761ea3b5e6b21b6635ace0d22c928333dcf7a06a22211d94a'
  assert H(get('historical/R49a/prefix-D1-D486/LEGACY-WRAPPER-PRESTART.json'))=='f2f5c37afc531af71c410e73fa3dfe698e74eec9f114013c73dd114668fc374f'
  assert git(repo,'rev-list','--parents','-1',d['sourceSeal']).decode().split()==[d['sourceSeal'],d['sourceResearch']] and git(repo,'rev-parse',d['sourceSeal']+'^{tree}',d['sourceResearch']+'^{tree}').decode().split()==[d['tree'],d['sourceResearchTree']]
  graph(repo,d); result,pins,src=validate(get,d,dsp)
  if native_live:
   for p,v in pins.items():
    for a,z in zip(cachekeys(d['inventory'][p]['module']),v['pair'],strict=True):
     f=repo/a;s=f.lstat();assert [s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns,s.st_ctime_ns]==z['identity'] and fh(f)==z['sha256'],f
   for p,z in src.items():
    f=repo/p;s=f.lstat();assert (s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns,s.st_ctime_ns,s.st_mode)==(z['dev'],z['ino'],z['bytes'],z['mtimeNs'],z['ctimeNs'],z['mode']),p
   assert git(repo,'rev-parse','HEAD','@{upstream}').decode().splitlines()==[d['sourceSeal']]*2 and git(repo,'status','--porcelain=v1','--untracked-files=all')==b'' and git(repo,'diff','--cached','--name-only')==b''
  result['members']=len(seen);result['aliases']=len(mf['logical']);result['fullPlanSHA256']=dsp['fullPlanSHA256'];result['ledgerSHA256']=dsp['ledgerSHA256'];return result

if __name__=='__main__':
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('evidence',type=Path);p.add_argument('--repo',type=Path,required=True);p.add_argument('--live',action='store_true'); a=p.parse_args();print(json.dumps(verify(a.evidence,a.repo,a.live),indent=2,sort_keys=True))

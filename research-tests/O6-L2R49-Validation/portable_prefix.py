#!/usr/bin/env python3
"""Independent, standard-library R49 raw and chronology verifier (no native cache needed)."""
import collections, hashlib, io, json, re, subprocess, tarfile
from pathlib import Path

SEAL='558f5e3c9fc3e594b42f0a85ef27a7cf9292a373'; TREE='40bb3d97653ee1a2c10e380e6f11103434b3a12b'
POS='fresh own positive PASS'; NEG='fresh expected-negative contract PASS'; BROKEN='fresh own BROKEN'
BUILD=re.compile(rb'^[ \t]*(?:\d+/[ \t]*\d+:[ \t]*)?Building\b[ \t]+([^\r\n]+)\r?\n?',re.M)
TTC=re.compile(rb'\binternal(?: compiler)? error\b|(?:TTC|TTM) File Write Error|\bFile Write Error\b|Unable to write[^\n]*\.(?:ttc|ttm)|out of memory|fatal error|uncaught exception|segmentation fault',re.I)

def H(b):return hashlib.sha256(b).hexdigest()
def unique(kv):
 d={}
 for k,v in kv:assert k not in d,k;d[k]=v
 return d
def J(b):return json.loads(b,object_pairs_hook=unique)
def oldest(p):return min(a['identity'][3] for a in p)
def newest(p):return max(a['identity'][3] for a in p)
def need(b,v):assert (len(b),H(b))==(v['bytes'],v['sha256']),v;return b

def replay(d,raw,get):
 inv=d['inventory'];package=d['seededPackage']; jobs=[package,*d['runOrder']]; se=package['allPred']; ex,=d['exactCommonSeedExceptions'];stats=collections.Counter(); phy={p:d['initialHistoricalLive'][p] for p in se};clock={p:r['sourceIdentity'] for p,r in inv.items()}|{package['path']:package['sourceIdentity']};assert len(inv)==1137 and sum(len(r['dependencies']) for r in inv.values())==14068 and len(se)==207 and len(jobs)==779
 seen=set(se);
 for i,j in enumerate(jobs[1:],1):
  p=j['path']; v=inv[p]; assert i==j['ordinal'] and j['unit']==f'D{i}' and p not in seen and j['allPred']==v['transitive']==sorted(set(v['dependencies'])|{a for x in v['dependencies'] for a in inv[x]['transitive']}) and set(j['allPred'])<=seen
  if j['planned']==POS:seen.add(p)
 assert len(seen)==946 and not any(j['path'].startswith('src/') for j in jobs[1:]);events=[];last_end='';last_ns=0;peak=None;zeros=[]; maxgap=0.;maxtail=0.; errors=[]
 ledger=[J(x) for x in raw.splitlines()]; assert len(ledger)<=len(jobs)
 for i,(l,j) in enumerate(zip(ledger,jobs)):
  u=j['unit'];p=j['path']; k=j['planned']; f=lambda s:get(u+s); p0=lambda s:J(f(s));
  r=p0('.receipt.json'); assert l['receipt']==H(f('.receipt.json')) and (l['unit'],l['path'],l['passed'],l['didSpawn'],l['start'],l['end'],l['status'])==(u,p,r['passed'],r['didSpawn'],r['start'],r['end'],r['status']);assert (r['sourceSeal'],r['tree'],r['sourceSHA256'],r['argv'],r['classification'])==(SEAL,TREE,j['sourceSHA256'],j['argv'],k) and r['authority'] and all(z['passed'] for z in events)
  pre=p0('.preflight.json'); dp=pre['allDependencyPins'];assert list(dp)==j['allPred'] and H(f('.preflight.json'))==r['preflightSHA256'] and r['beforeSource']==clock[p]==pre['sourceIdentityBefore'] and H(f('.source'))==j['sourceSHA256']; dest=r['sourceFinalIdentity']
  assert all(clock[p][a]==dest[a] for a in dest if a!='ctimeNs' or not j['force'])
  if r['didSpawn']:
   pr=p0('.primary.json'); born=p0('.spawn.json'); pres=p0('.prespawn.json'); out=f('.log'); se0=f('.stderr'); trace=f('.rss.jsonl');
   assert pr['directPopenReturned'] and pr['construction']==born==r['directPopen'] and r['primarySHA256']==H(f('.primary.json')) and pr['startUTC']==r['start'] and last_end<r['start'] and last_ns<=pr['startNs']<=pr['endNs'];assert H(out)==r['streamSHA256']==pr['rawSHA256'] and H(se0)==r['stderrSHA256']==pr['stderrSHA256'] and H(trace)==pr['traceSHA256']; assert H(f('.prespawn.json'))==r['prespawnSHA256']==born['preSpawnTicket'] and H(f('.preflight.json'))==pres['preflight'] and born['lane']=='lane2' and (born['nativeDirectParentPID'],born['argv'],born['env'],born['cwd'],born['authority'])==(pres['controllerPID'],j['argv'],d['env'],pres['cwd'],r['authority']) and born['cwd'].endswith('/dgamma-lane2')
   assert pr['rssGuardKiB']==j['rssGiB']<<20 and pr['exit']==r['exit'] and born['pid']==born['group']==born['privateSession'];samples=[J(x) for x in trace.splitlines()]; peaks=[]
   for sm in samples:
    rows=sm['rows'];rr=sum(x['rssKiB'] for x in rows) if rows else None;assert rr==sm['treeRSSKiB'];
    if rr is not None:peaks.append(rr)
   pp=max(peaks,default=None); assert pp==pr['peakSampledTreeRSSKiB']==r['peakSampledTreeRSSKiB'] and len(peaks)==pr['sampleCount'];
   if pp is not None and (peak is None or pp>peak['kiB']):peak=dict(kiB=pp,unit=u,guardKiB=pr['rssGuardKiB'])
   if not peaks:zeros.append(u)
   if r['passed']:assert len(samples)==pr['sampleAttempts'] and all(0<=v['sinceSpawnSeconds'] for v in samples)
   maxgap=max(maxgap,pr['firstAttemptSeconds'] or 0,pr['maxGapBetweenAttemptsSeconds'] or 0);maxtail=max(maxtail,max([s['sampleSeconds'] for s in samples],default=0))
   stats.update(starts=1,sampleAttempts=pr['sampleAttempts'],samples=len(peaks),outBytes=len(out),errBytes=len(se0),rssTraceBytes=len(trace));last_end=r['end'];last_ns=pr['endNs']
  else:assert not r['passed'];stats['prestarts']+=1
  if r['date']:
   t=p0('.mtime-trigger.json');assert j['force'] and t==r['date'] and t['authorizedClock']==r['authority'];assert (t['unit'],t['path'],t['sourceSHA256'])==(u,p,j['sourceSHA256']) and all(t['sourceActual'][a]==clock[p][a] for a in clock[p]);
   for x in ('.mtime-restore.json','.final-restore.json'):
    if len(r['restores'])==2:
     q0=p0(x);assert q0['restoredExactTimes'] and q0['sourceSHA256']==j['sourceSHA256'] and q0['triggerJournalSHA256']==H(f('.mtime-trigger.json')) and all(q0['afterIdentity'][a]==t['sourceActual'][a] for a in ('atimeNs','mtimeNs','dev','ino','bytes','mode'))
   if len(r['restores'])==2:
    assert r['restores']==[H(f(x)) for x in ('.mtime-restore.json','.final-restore.json')];stats['dualRestores']+=1
   else:assert not r['passed']
  else:assert not r['restores'] and (not j['force'] or not r['passed'])
  if r['passed']:
   assert r['didSpawn'] and pr['knownDirectWait'] and pr['ownGroupDrained'] and not pr['error'] and pr['exit']==(1 if k in (NEG,BROKEN) else 0) and (pp is None or pp<pr['rssGuardKiB']) and maxgap<=1 and maxtail<=1 and not r['dependencyCacheOrSourceDrift'],u
   pair=r['usableTargetPair']; bdy=oldest(pair) if k==POS else pr['startNs']; mono='research' if i else 'package';rec=collections.Counter();
   for q,v in dp.items():
    w=phy[q]; assert v==w|dict(sourceIdentity=clock[q],immutableSeed=q in se) and w['end']<r['start'] and oldest(w['pair'])>=clock[q]['mtimeNs'] and newest(w['pair'])<=bdy,(u,q,'boundary');stats[mono+'InputsPhysicalAndCompletion']+=1
    for a in inv[q]['transitive']:
     q0=phy[a]; common=q in se and a in se;assert a in dp and (q0['end']<=w['end'] if common else q0['end']<w['end']);rec['recursive']+=1
     if newest(q0['pair'])>oldest(w['pair']):
      assert common and (q,a,w,q0,w['end'])==(ex['path'],ex['dependency'],ex['pair'],ex['dependencyPair'],q0['end']);rec['exactSeedExceptions']+=1
   # Historical runner initializes a zero exactSeedExceptions key after first recursion.
   assert all(r['recursive'].get(a,0)==rec[a] for a in {'recursive','exactSeedExceptions'}) and len(dp)==r['dependencyComparisons'];stats[mono+'Recursive']+=rec['recursive'];stats[mono+'ExactSeedExceptions']+=rec['exactSeedExceptions']
   if i:
    assert BUILD.findall(out)==[f"{inv[p]['module']} ({born['cwd']}/{p})".encode()] and not BUILD.findall(se0); out0=BUILD.sub(b'',out);body=out0+se0; assert not (out0 and se0) and H(body)==r['bodySHA256'] and not TTC.search(body)
    q=d['qualification'];before=r['initialPair'];after=r['observedFinalPair'];assert before==j['initialCachePair']
    if k==POS:
     w=q['warningBodies'].get(p);assert body==(w['exactUTF8'].encode() if w else b'') and b'Error:' not in body and len(before)==len(after)==len(pair)==2 and after==pair and all(a and b and a['identity'][3:5]!=b['identity'][3:5] and max(pr['startNs'],r['date']['triggerMtimeNs'])<=b['identity'][3]<=pr['endNs'] for a,b in zip(before,after,strict=True));
     phy[p]=dict(invocation=u,end=r['end'],pair=pair,sourceSHA256=j['sourceSHA256']);stats['POS']+=1;stats['qualifiedWarnings']+=bool(w)
    elif k==NEG:
     w=q['negativeBodies'][p];a=q['coreAuthority'][p]['authoritativeContract'];assert (len(body),H(body))==(w['nativeBodyBytes'],w['nativeBodySHA256']) and all(a[key].encode() in body for key in ('symbol','expectedDiagnostic')) and before==after==[None,None] and not pair and not r['date'];stats['exactNEG']+=1
    else:assert k==BROKEN and body==q['qualifiedBroken'][p]['diagnostic'].encode() and before==after==q['qualifiedBroken'][p]['exclusiveUnusedPair'] and not pair and r['date'];stats['oldBROKEN']+=1
   else:assert not out and not se0 and not pair and not r['date'] and r['noPackageBuildWrites'] and r['initialPair']==r['observedFinalPair']==[] and len(dp)==207;stats['PACKAGE']+=1
  else:errors.append(dict(unit=u,status=r['status'],didSpawn=r['didSpawn'],error=r['error']))
  events.append(l);clock[p]=dest
 return dict(actual=dict(stats),peak=peak,zeroSampleUnknownPeak=zeros,maxGapSeconds=maxgap,maxSampleAttemptSeconds=maxtail,errors=errors,events=events),phy,clock

def verify(root,repo=None):
 m=J((root/'RAW-MANIFEST.json').read_bytes()); fl=m['fronts'];loc=m['aliases']; packs=m['streams']; wanted={}
 for k,v in loc.items():
  rel=Path(k);assert not rel.is_absolute() and '..' not in rel.parts and rel.suffix.lower() not in ('.ttc','.ttm','.pyc');
  assert v['member']=='payload/'+v['sha256']; wanted.setdefault(v['stream'],{})[v['member']]=v
 assert set(wanted)==set(packs); raw={}
 for part,row in packs.items():
  p=root/part;assert p.stat().st_size==row['bytes'] and row['bytes']<100_000_000
  with p.open('rb') as f:assert hashlib.file_digest(f,'sha256').hexdigest()==row['sha256']
  seen=set();tab=wanted[part];
  with tarfile.open(p,'r|gz') as t:
   for x in t:
    k=x.name;assert x.isfile() and k not in seen and k in tab and x.size==tab[k]['bytes'];seen.add(k); b=t.extractfile(x).read();need(b,tab[k]); assert k not in raw;raw[k]=b
  assert seen==set(tab) and len(seen)==row['members']
 def get(k):
  x=loc[k];return need(raw[x['member']],x)
 for f,x in fl.items():need((root/f).read_bytes(),x);assert (root/f).read_bytes()==get(f)
 d=J(get('FULL-PLAN.json'));z=J(get('DISPOSITION.json'));assert H(get('FULL-PLAN.json'))==z['fullPlanSHA256'] and z['sourceSeal']==SEAL and z['tree']==TREE
 samples,phy,clocks=replay(d,get('NATIVE-LEDGER.jsonl') if 'NATIVE-LEDGER.jsonl' in loc else b'',get)
 assert samples==z['native']; assert len(phy)==z['liveCurrent'] and z['qualifiedResearch']==sum(samples['actual'].get(k,0) for k in ('POS','exactNEG','oldBROKEN')) and z['outsideHOLD']==(z['qualifiedResearch']<778)
 assert set(z['rows'])==set(d['inventory']) and z['eligibleRemaining']==list(range(z['qualifiedResearch']+1,779)); assert z['untouchedOriginals']==[j['ordinal'] for j in d['runOrder'] if j['unit'] not in {x['unit'] for x in samples['events']} and j['unit'] not in {x['unit'] for x in z['unbound']}]
 assert all(z['rows'][p]['liveGeneration']==x and z['rows'][p]['sourceIdentity']==clocks[p] for p,x in phy.items())
 raw_ledger=get('NATIVE-LEDGER.jsonl') if 'NATIVE-LEDGER.jsonl' in loc else b''; assert H(raw_ledger)==z['cumulativeLedgerSHA256'];
 authority_by_unit={}; preceding_row_count=0; prior_scope=None
 for scope in z['scopes']:
  p=scope['scopeDirectory']; ap=f'{p}/AUTHORIZATION.json'; pp=f'{p}/PREFIX-PROPOSAL.json';tt=f'{p}/CONTROLLER-TERMINAL.json'; assert H(get(ap))==scope['authority'] and H(get(pp))==scope['proposal'] and H(get(tt))==scope['terminal']
  grant=J(get(ap));p0=J(get(pp));t=J(get(tt));assert grant['proposalSHA256']==scope['proposal'] and p0['fullPlanSHA256']==z['fullPlanSHA256'] and grant['first']==scope['first'] and grant['last']==scope['last'];
  for k,rel in [('preflightSHA256','PREFIX-PREFLIGHT.json'),('segmentSHA256','SEGMENT.json'),('dateManifestSHA256','TARGET-DATES.json')]:assert H(get(f'{p}/{rel}'))==grant[k]
  assert t.get('ledgerEndSHA256') is None or H(b''.join(raw_ledger.splitlines(keepends=True)[:scope['ledgerRowsAtTerminal']]))==t['ledgerEndSHA256']
  cr=J(get(f'{p}/CUSTODY-OWNED.json')); assert cr['pid']==t['controllerPID'] and cr['grantAuthority']==scope['authority'] and cr['prefixProposal']==scope['proposal'];
  disp=J(get(f'{p}/DISPATCH-AUTHORIZATION.json')); assert disp['immutableBefore']==scope['authority'] and disp['dispatchSHA256']==H(get('dispatch.py')) and disp['proposal']==scope['proposal'] and disp['verbatim'];
  assert (scope['first']==1)==(prior_scope is None) and (scope['first']==1)==grant['packageSeparate']
  if prior_scope:
   assert prior_scope['allSelectedQualified'] and grant['priorTerminalSHA256']==prior_scope['terminal'] and grant['priorReceiptPrefix']==H(b''.join(raw_ledger.splitlines(keepends=True)[:preceding_row_count]))
  m0=J(get(f'{p}/TARGET-DATES.json')); jobs=d['runOrder'][scope['first']-1:scope['last']]; assert m0['packageNoDate']==grant['packageSeparate']
  assert m0['dated']==[{k:j[k] for k in ('unit','path','sourceSHA256','initialCachePair')}|dict(sourceIdentity=d['inventory'][j['path']]['sourceIdentity']) for j in jobs if j['force']] and m0['negativeWithoutDate']==[j['unit'] for j in jobs if j['planned']==NEG];
  for j in ([d['seededPackage']] if grant['packageSeparate'] else [])+jobs:
   u=j['unit'];assert u not in authority_by_unit;authority_by_unit[u]=scope['authority'],cr['pid']
  prior_scope=scope;preceding_row_count=scope['ledgerRowsAtTerminal']
 if z['scopes']:
  assert preceding_row_count==len(samples['events']);
  for l in samples['events']:
   u=l['unit']; a,pid=authority_by_unit[u]; rr=J(get(u+'.receipt.json')); assert rr['authority']==a and (not rr['didSpawn'] or rr['directPopen']['nativeDirectParentPID']==pid)
 if 'houseSourceReview' in z:
  review=z['houseSourceReview']; assert review==J(get('R49-HOUSE-REVIEW-DISPOSITION.json')) and review['reviewSHA256']==H(get('R49-HOUSE-SOURCE-REVIEW.md'))=='a1528e49430b2261d26326ad89cb68ef9663f2198c1c4514c84b5fb9b214ff9f';
  assert review['originalPrestart']==H(get('prefix-D1-D486/LEGACY-WRAPPER-PRESTART.json')) and review['authorizedDispatch']==H(get('dispatch.py')) and review['dispatchGrant']==H(get('prefix-D1-D486/DISPATCH-AUTHORIZATION.json'))
 if repo is not None:
  for f,v in d['history']['portableGit'].items():
   b=subprocess.check_output(['git','show',SEAL+':'+f],cwd=repo); need(b,v); assert hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()==v['blob']
 return dict(verified=True,qualifiedResearch=z['qualifiedResearch'],liveCurrent=len(phy),outsideHOLD=z['outsideHOLD'],actual=samples['actual'],members=len(raw),aliases=len(loc),streams=packs,scopes=len(z['scopes']),manifestSHA256=H((root/'RAW-MANIFEST.json').read_bytes()),dispositionSHA256=H(get('DISPOSITION.json')),ledgerSHA256=H(raw_ledger))

if __name__=='__main__':
 import argparse
 a=argparse.ArgumentParser();a.add_argument('root',type=Path);a.add_argument('--repo',type=Path); args=a.parse_args();print(json.dumps(verify(args.root,args.repo),sort_keys=True,indent=2))

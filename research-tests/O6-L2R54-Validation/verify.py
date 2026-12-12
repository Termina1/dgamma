#!/usr/bin/env python3
"""Read-only standalone replay of the exact L2R54 source/check evidence."""
import argparse, collections, gzip, hashlib, json, os, re, stat, subprocess, tarfile
from pathlib import Path
BASE='c352466385b334c1d61295c21a789d3de9308958'
TREE='32d2520491779d5d9e359cd86171ff1c5021c62c'
SOURCEBASE='53fd1638f8ad74940a2a5d2302e3cc21961c1157'
PREFIX='research-tests/O6-L2R54-Sources/DGamma/'
HIST='research-tests/O6-L2R53-Sources/DGamma/'
P2=HIST+'L2R53NativePublisher.idr'; P2B=HIST+'L2R53PublishingLives.idr'; MTARGETS=(P2,P2B)
SPEC={P2:(b'A singleton publisher life carries both checked edges and the exact\n||| active owned-table readback for the fiber in its reached registry.',b'A checked two-edge life with active owned-key readback\n||| for the fiber in its reached registry.'),
      P2B:(b'Operation-built expected cells for the new original branch. The two\n||| real Finishes do not use the historical empty-program root cells.',b'Operation-built expected cells for the new original branch. The two\n||| expected Finish cells use the new publishing components.')}

H=lambda x:hashlib.sha256(x).hexdigest()

def unique(kv):
 out={}
 for k,v in kv:assert k not in out,k;out[k]=v
 return out

def J(b):return json.loads(b,object_pairs_hook=unique)
def filehash(p):
 with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()

def verify(e,repo):
 gg=lambda *a:subprocess.check_output(['git',*a],cwd=repo,env={**os.environ,'GIT_OPTIONAL_LOCKS':'0'})
 gs=lambda *a:gg(*a).decode().splitlines(); z=J((e/'DISPOSITION.json').read_bytes());i=J((e/'PORTABLE-INDEX.json').read_bytes()); a=e/'RAW-EVIDENCE.tar.gz'; arc=i['archive']; loc=i['logical']
 assert (a.stat().st_size,filehash(a))==(arc['bytes'],arc['sha256']) and a.stat().st_size<64*(1<<20)
 payload={}
 with tarfile.open(a,mode='r|gz') as f:
  for x in f:
   assert x.isfile() and x.name not in payload;raw=f.extractfile(x).read(); assert x.name=='payload/'+H(raw);payload[x.name]=raw
 assert len(payload)==arc['members'] and set(payload)=={x['member'] for x in loc.values()}
 for n,x in loc.items():
  p=Path(n); assert not p.is_absolute() and '..' not in p.parts and not n.endswith(('.ttc','.ttm','.pyc')) and len(payload[x['member']])==x['bytes'] and x['member']=='payload/'+x['sha256']
 def get(n):return payload[loc[n]['member']]
 def read(n):return J(get(n))
 h=z['head']; assert h==i['source'] and gs('rev-parse',h+'^{tree}',BASE+'^{tree}')==[z['tree'],TREE] and z['tracking']==BASE and gs('rev-parse',BASE+'^')==[SOURCEBASE]
 assert not gg('diff','--name-only','452420c7',h,'--','src/','dgamma.ipkg') and gs('rev-parse',h+':src/DGamma/CP3.idr')==['eeaa70aa4414648bb2a1173d58244267997d16d7']
 assert H(gg('show',h+':src/DGamma/CP3StatementChecks.idr'))=='4f6fee4bd1d937a7836d7ce61ed7c91e782f6ed82b3766a7164b7f4316659fab'
 changed=set(gs('diff','--name-only',BASE,h,'--'));assert changed==set(i['sourcePaths'])==set(z['changedOrNew']) and set(MTARGETS)<=changed and all(p in MTARGETS or (p.startswith(PREFIX) and p.endswith('.idr')) for p in changed)
 assert all(get('committed-source/'+p)==gg('show',h+':'+p) for p in changed)
 for pp,(text,repair) in SPEC.items():
  before=gg('show',BASE+':'+pp);after=gg('show',h+':'+pp);assert before.count(text)==1 and after==before.replace(text,repair)
 sourceDiff=gg('-c','color.ui=false','diff','--no-ext-diff','--binary',BASE,h,'--'); assert sourceDiff==get('IMMUTABLE-SOURCE.diff') and H(sourceDiff)==i['sourceDiffSHA256']
 reviewDiff=gg('-c','color.ui=false','diff','--no-ext-diff','--no-renames','--binary','--full-index',BASE,h,'--','*.idr'); rv=i['houseSourceSpot']; assert rv['base']==BASE and rv['head']==h and rv['tree']==z['tree'] and reviewDiff==get('HOUSE-SPOT.diff') and rv['diff']==H(reviewDiff) and H(get('SOURCE-SPOT.md'))==rv['verdict'] and rv['accepted'] is True
 stand=read('STANDSTILL.json'); rr53=read('R53-PORTABLE.json'); base=read('ENTRY-LIVE-PINS.json'); iv=base['inventory']; l=base['pins']; seed=set(base['seeded']); ex=base['exception']
 assert rr53['verified'] and (rr53['maps'],rr53['actualStarts'],rr53['live'],rr53['freshClosure'],rr53['separatePackage'])==(130,65,990,17,1) and len(l)==990 and len(iv)==1181 and len(seed)==207
 assert rr53==J(gg('show',BASE+':research-tests/O6-L2R53-Validation/PORTABLE-READBACK.json')) and set(iv)==set(gs('ls-tree','-r','--name-only',BASE,'--','src','research','research-tests'))&{k for k in gs('ls-tree','-r','--name-only',BASE) if k.endswith('.idr')}
 priorDisp=J(gg('show',BASE+':research-tests/O6-L2R53-Validation/DISPOSITION.json'));assert l=={p:k['pin'] for p,k in priorDisp['live'].items()}
 norm=J(gg('show',h+':research-tests/O6-R205-POST-FROZEN-BASELINE.json'))['frozen']
 assert stand['frozen']==z['frozen']==norm and z['census']==stand['census']==[1,2,0,0,0,1,0]
 for p,v in norm['protectedModuleHashes'].items():assert H(gg('show',h+':'+p))==v
 for j in norm['holeStatements'].values():assert j['declarationVerbatim'].encode() in gg('show',h+':'+j['path']) and H(j['declarationVerbatim'].encode())==j['declarationSHA256']
 rawf=lambda p:gg('show',h+':'+p)
 spine=lambda p:rawf('research/DGamma/CP5Confluence'+p+'Spike.idr')
 local=spine('LocalDiamond'); idx=local.index(b'0 adjacentSwapSuffixSpike :'); cross=spine('CrossTrace'); mark=b'0 operationalAdjacentBlockSwapSpike :'; ren=spine('RenamingComposition'); bridge=b'record ReplayedCanonicalEndpointBridge\n'
 regions={'adjacentSwapSuffixSpike':local[idx:idx+1470],'O19Body':mark+cross.split(mark,1)[1].split(b'\n\n',1)[0],'LocalDiamond':local,'DeletionChain':spine('DeletionChain'),'ReplayedCanonicalEndpointBridge':bridge+ren.split(bridge,1)[1].split(b'\n\n||| Record-style compatibility eliminator',1)[0]}
 assert {k:dict(bytes=len(v),sha256=H(v)) for k,v in regions.items()}==norm['regions']
 allSpikePaths=gs('ls-tree','-r','--name-only',h,'--','research/DGamma'); matches=lambda name:[p for p in allSpikePaths if p.endswith(name+'Spike.idr') and Path(p).name.startswith('CP5')]
 assert all(len(matches(k))==1 for k in ('CanonicalSort','CrossTrace','DeletionChain','LocalDiamond','O19Surface','RenamingComposition','WorkMeasure'))
 assert [len(re.findall(rb'\?[a-zA-Z_]\w*',rawf(matches(k)[0]))) for k in ('CanonicalSort','CrossTrace','DeletionChain','LocalDiamond','O19Surface','RenamingComposition','WorkMeasure')]==z['census']
 md={x['module']:p for p,x in iv.items()}; ds={p:set(x['direct']) for p,x in iv.items()}; tt={p:set(x['all']) for p,x in iv.items()}; hs={p:x['sha'] for p,x in iv.items()}
 builds=re.compile(rb'^[ \t]*(\d+)/[ \t]*(\d+):[ \t]+Building[ \t]+([^\r\n]+)\r?\n',re.M)
 mods=re.compile(rb'^module[ \t]+([\w.]+)',re.M); imports=re.compile(rb'^import[ \t]+(?:public[ \t]+)?(DGamma\.[\w.]+)',re.M)
 starts=cnt=0; last=b''; head=BASE; p2={}; seq=[]; dated=set(); ds0=[]; stats=collections.Counter(); peak=0; pending=[]; gap=0
 ledger=get('jobs/LEDGER.jsonl'); assert H(ledger)==z['nativeLedger']; rows=list(map(J,ledger.splitlines())); assert len(rows)==z['actualNativeRows']
 for row in rows:
  u=row['unit'];p=row['path'];f=lambda n:'jobs/'+u+'/'+n; m=row['mode']; pkg=p=='dgamma.ipkg'
  rec=get(f('receipt.json'));r=J(rec); assert H(rec)==row['receipt'] and read(f('terminal.json'))==row and row['parent']==head
  if not row['started']:assert f('native.spawn.json') not in loc;stats['prestart']+=1;continue
  starts+=1; assert (row['start'] or '').encode()>=last;last=row['end'].encode();
  assert not row['unresolved']
  pf=read(f('preflight.json'));j=pf['job']; pre=read(f('prespawn.json')); src=get(f('candidate.source')); main=read(f('native.primary.json')); spawn=read(f('native.spawn.json'));raw=get(f('native.log'));err=get(f('native.stderr')); rss=get(f('native.rss.jsonl')); auth=pf['scope'];
  assert (spawn,spawn['argv'],spawn['env'],spawn['cwd'])==(main['construction'],pre['argv'],pre['env'],pre['cwd']) and spawn['argv']==j['argv'] and spawn['preSpawnTicket']==H(get(f('prespawn.json')))
  assert (main['knownDirectWait'],main['ownGroupDrained'],main['directPopenReturned'],main['exit'])==(True,True,True,row['exit']); assert spawn['lane']=='lane2' and main['rssGuardKiB']==j['rssGiB']*(1<<20)
  assert H(src)==row['sha256']==j['sha256'] and H(raw)==row['raw']==main['rawSHA256'] and H(err)==row['stderr']==main['stderrSHA256'] and H(rss)==main['traceSHA256']
  assert H(get(f('preflight.json')))==row['preflight']==pre['preflight'] and H(get(f('native.primary.json')))==row['primary']
  grant='grants/'+auth; a0=read(grant+'-AUTH.json'); q=read(grant+'-PROPOSAL.json'); assert H(get(grant+'-AUTH.json'))==row['authority']==spawn['authority'] and a0['proposalSHA256']==H(get(grant+'-PROPOSAL.json'))==pf['proposal'] and j in q['jobs'] and pf['authority']==row['authority']
  wait=read(grant+'.wait.json');assert wait['directWaitKnown'] and wait['ownGroupDrained'] and wait['controllerSHA256']==H(get(grant+'.controller.json'))
  samples=list(map(J,rss.splitlines())); peaks=[s['treeRSSKiB'] for s in samples if s['treeRSSKiB'] is not None];assert main['sampleAttempts']==len(samples) and main['sampleCount']==len(peaks) and main['peakSampledTreeRSSKiB']==max(peaks,default=None) and max(peaks,default=0)<=main['rssGuardKiB'];
  if main['maxGapBetweenAttemptsSeconds'] is not None:assert main['maxGapBetweenAttemptsSeconds']<=1;gap=max(gap,main['maxGapBetweenAttemptsSeconds'])
  peak=max(peak,max(peaks,default=0))
  d=set() if pkg else {md[x.decode()] for x in imports.findall(src)}; cl=seed if pkg else d|set().union(*(tt[k] for k in d)); assert cl==set(pf['pred'])==set(j['allPred'])
  rec_count=ex_count=0
  for k,v in pf['pred'].items():
   pin=l[k]; assert pin==v['pin'] and pin['end']<row['start'] and pin['sourceSHA256']==hs[k]
   for dep in tt[k]:
    z0=l[dep]; rec_count+=1;assert z0['end']<=pin['end'] and ((k in seed and dep in seed) or z0['end']<pin['end'])
    if max(x['identity'][3] for x in z0['pair'])>min(x['identity'][3] for x in pin['pair']):
     assert (ex['path'],ex['dependency'],ex['pair'],ex['dependencyPair'])==(k,dep,pin,z0);ex_count+=1
  assert row['counters']==pf['counters']==dict(paired=len(cl),recursive=rec_count,exactSeed=ex_count)
  def cmap(n):
   ref=read(f(n+'.json'));b=get(f(ref['file']));assert H(b)==ref['sha256'] and len(b)==ref['bytes'];plain=gzip.decompress(b);assert H(plain)==ref['rawSHA256'] and len(plain)==ref['rawBytes'];actual=J(plain);assert len(actual)==ref['entries'];return actual
  b=cmap('cache.before');c=cmap('cache.after'); assert H(get(f('cache.before.json')))==pre['cacheBefore']==row['cacheBefore'] and H(get(f('cache.after.json')))==row['cacheAfter']
  if pending:assert b==pending[0]
  else:assert H((json.dumps(b,ensure_ascii=True,sort_keys=True,separators=(',',':'))+'\n').encode())==base['entryCacheSHA256']
  pending=[c]; added=set(c)-set(b);removed=set(b)-set(c); delta={p for p in b.keys()|c.keys() if b.get(p)!=c.get(p)}; inDirs={k for k in delta if stat.S_ISDIR((b.get(k) or c.get(k))[0][5])};mod=j['module'];cachepaths=lambda mod: ['build/ttc/2025081600/'+mod.replace('.','/')+ext for ext in ('.ttc','.ttm')]; target=set() if pkg else set(cachepaths(mod));
  assert delta-inDirs<=target and inDirs<={str(Path(k).parent) for k in target};assert all(k in b and k in c and b[k][1] is None and c[k][1] is None and all(b[k][0][i]==c[k][0][i] for i in (0,1,5,7,8,9,10)) and c[k][0][6]-b[k][0][6]==sum(str(Path(x).parent)==k for x in added)-sum(str(Path(x).parent)==k for x in removed) for k in inDirs)
  for dep,v in pf['pred'].items():
   for cn,pin in zip(cachepaths(iv[dep]['module'] if dep in iv else next(m for m in md if md[m]==dep)),v['pin']['pair'],strict=True):assert (b[cn][0][:5],b[cn][1])==(pin['identity'],pin['sha256']) and b[cn]==c[cn]
  if row['passed']:
   own=builds.findall(raw);assert row['exit']==0 and not main['error'] and not err and not builds.sub(b'',raw) and len(own)==(0 if pkg else 1) and not removed and delta-inDirs==target
   if not pkg:assert own[0][0]==own[0][1] and own[0][2]==(mod+' ('+str(Path(spawn['cwd'])/p)+')').encode()
   bindings=read(f('binding.json'));assert H(get(f('binding.json')))==row['binding'] and bindings['receipt']==row['receipt'];
   if m=='proof':
    if u not in ('M01-1','M02-1'):assert set(p2)==set(MTARGETS)
    head=row['head'];seq.append(head);assert gs('rev-parse',head+'^')==[row['parent']] and gg('show',head+':'+p)==src and gs('diff','--name-only',head+'^',head)==[p]
    assert mods.findall(src)==[mod.encode()];md[mod]=p;ds[p]=d;tt[p]=cl;hs[p]=H(src)
    for child in list(l):
     if p in tt[child]:l.pop(child,None)
    if p in MTARGETS:
     assert u==f'M{MTARGETS.index(p)+1:02d}-1' and not row['dated'] and row['decl'] is None
     p2[p]=dict(unit=u,receipt=row['receipt'],binding=row['binding'],sha=H(src),head=row['head'])
    else:assert row['decl'] is not None
   if not pkg:
    pin=bindings['pin'];assert pin==dict(invocation=u,end=row['end'],pair=r['targetAfter'],sourceSHA256=H(src));l[p]=pin
    for n,v in zip(cachepaths(mod),pin['pair'],strict=True):assert c[n][0][:5]==v['identity'] and c[n][1]==v['sha256'] and (n not in b or b[n]!=c[n]);assert main['startNs']<=v['identity'][3]<=main['endNs']
    assert all(max(v['identity'][3] for v in l[k]['pair'])<=min(v['identity'][3] for v in pin['pair']) for k in cl)
  elif m=='proof' and row['changed']:
   rev=read(f('revert.json'));assert rev['receipt']==row['receipt'] and rev['noPairReuse'] and rev['restoredSHA256']==(H(gg('show',head+':'+p)) if gg('ls-tree',head,'--',p) else None);l.pop(p,None)
  if row['dated']:
   t=read(f('date.trigger.json'));assert j['force'] and m=='validate' and not pkg and p not in dated and t['sourceSHA256']==H(src) and row['restores']==[H(get(f(n+'.json'))) for n in ('date.restore1','date.restore2')];dated.add(p)
   for n in ('date.restore1','date.restore2'):
    v=read(f(n+'.json'));assert v['restoredExactTimes'] and (v['atimeNs'],v['mtimeNs'],v['inode'])==(t['originalAtimeNs'],t['originalMtimeNs'],t['sourceActual']['ino']) and v['triggerJournalSHA256']==H(get(f('date.trigger.json')))
  if m=='validate':assert row['passed'];ds0.append(p)
  stats['PACKAGE' if pkg else m+'-pass' if row['passed'] else m+'-reject']+=1
 actual_affected=changed|{p for p in tt if tt[p]&changed};p2_reverse={m:sorted(p for p in tt if m in tt[p]) for m in MTARGETS}
 assert p2_reverse==stand['p2Reverse'] and p2==stand['p2'] and starts*2==z['actualWholeMaps']
 assert head==h and seq==gs('rev-list','--reverse',BASE+'..'+h) and ds0[0]=='dgamma.ipkg' and set(ds0[1:])==dated==actual_affected==set(z['DRequired'])==set(z['DQualified']) and len(ds0)==len(dated)+1
 assert len(l)==990+len(changed)-2 and len(ds)-len(l)==191 and (len(ds),sum(map(len,ds.values())))==(z['graph']['paths'],z['graph']['edges'])
 assert {p:v['pin'] for p,v in z['live'].items()}==l and not z['full']
 support=l['src/DGamma/CP4SupportSolution.idr']; assert support['inherited'] and support['pair'][0]['sha256']=='0572d487cd7d341c091a94b5fa1d6d6685eade50c2b618f38ffc19fca7dce340' and support['pair'][0]['identity'][3]==1788997534000000000
 return dict(verified=True,source=h,tree=z['tree'],sourceDiff=i['sourceDiffSHA256'],archive=arc,aliases=len(loc),actualStarts=starts,sourceBindings=len(seq),mathBindings=len(seq)-2,maps=starts*2,stats=dict(stats),totalDualRestores=len(dated),freshClosure=len(dated),separatePackage=1,live=len(l),peakKiB=peak,maxRSSInterval=gap,reviewSHA256=rv['verdict'],P2=p2,P2Reverse=p2_reverse,census=z['census'])

if __name__=='__main__':
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('evidence',type=Path);p.add_argument('--repo',type=Path,required=True);a=p.parse_args();print(json.dumps(verify(a.evidence.resolve(),a.repo.resolve()),sort_keys=True,indent=2))

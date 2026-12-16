#!/usr/bin/env python3
"""Read-only L2R49 portable validation replay (Python stdlib, sealed clone, no build).
Arguments: evidence directory (packaged files) and --repo (Git clone containing R48).
Compiler paths, times, environments and pairs are evidence, not imported files.
"""
import argparse
import collections
import hashlib
import io
import json
from pathlib import Path
import re
import subprocess
import tarfile

import portable_prefix as replay

SEAL=replay.SEAL
TREE=replay.TREE
SRC='e650cbd74b726c6778582abc223c71f177561c13'
STREE='11699c0eaeef6c0e89ef58cd69f8abe85ca576b6'
HOLD='6d47e4f15f62f1b4b848956d42011946c30d982ac8803153ee35a293a5f44fc1'
PLAN='c55b8e8c651275263181dd8806808e8963db8db630ae8c33bf68e8d02d4db541'
PREFIX='0c5b19cf2cac69d57f2a79243722f87ba45abc689facc570f38fcabc7efa3ec1'
TERMINAL='febf59cead7fa59f779cdb3c1680ec3f14c1fcfcb56ef6cf8bfc0261bd6a97ed'
OLD_DISPATCH='0d96f5a2cfc40ad8cfb6bc371157a4321f6ef6e48e5c4c1794279bee6bd70583'
REVIEW='a1528e49430b2261d26326ad89cb68ef9663f2198c1c4514c84b5fb9b214ff9f'
G=1<<30

H,J,need=replay.H,replay.J,replay.need


def safe(s):
 p=Path(s);assert not p.is_absolute() and p.parts and '..' not in p.parts and p.as_posix()==s and p.suffix.lower() not in ('.ttc','.ttm','.pyc','.exe','.so','.dylib'),s
 return p


def stream(root,streams,aliases):
 expected={n:{} for n in streams}
 for k,v in aliases.items():
  safe(k);assert v['member']=='payload/'+v['sha256']; prev=expected[v['stream']].setdefault(v['member'],v);assert prev==v
 content={}
 for n,x in streams.items():
  p=root/safe(n);
  with p.open('rb') as f:assert p.stat().st_size==x['bytes'] and hashlib.file_digest(f,'sha256').hexdigest()==x['sha256']
  tab=expected[n]; assert len(tab)==x['members']; got=set()
  with tarfile.open(p,'r|gz') as tar:
   for ent in tar:
    assert ent.isfile() and ent.name in tab and ent.name not in content and ent.name not in got
    assert ent.size==tab[ent.name]['bytes']; content[ent.name]=need(tar.extractfile(ent).read(),tab[ent.name]);got.add(ent.name)
  assert got==set(tab)
 return content


def git_src(repo,inv,pkg):
 def git(*args,**kw):return subprocess.check_output(['git',*args],cwd=repo,**kw)
 for ref,fh in [(SEAL+'^{tree}',TREE),(SEAL+'^',SRC),(SRC+'^{tree}',STREE)]:assert git('rev-parse',ref).decode().strip()==fh
 vals={p:(v['gitBlob'],v['sha'],v['size']) for p,v in inv.items()}
 vals[pkg['path']]=(git('rev-parse',SEAL+':'+pkg['path']).decode().strip(),pkg['sourceSHA256'],pkg['sourceIdentity']['bytes'])
 tr={}
 for ln in git('ls-tree','-rz','--full-tree',SEAL).split(b'\0'):
  if ln:
   meta,p=ln.split(b'\t'); mode,typ,h=meta.decode().split(); p=p.decode()
   if p.endswith('.idr') or p==pkg['path']:
    assert mode=='100644' and typ=='blob';tr[p]=h
 assert tr=={p:v[0] for p,v in vals.items()}
 fd=io.BytesIO(git('cat-file','--batch',input=b''.join((v[0]+'\n').encode() for v in vals.values())))
 out={}
 for p,(h,sha,n) in vals.items():
  assert fd.readline().decode().strip()==f'{h} blob {n}';b=fd.read(n);assert fd.read(1)==b'\n' and H(b)==sha,p;out[p]=b
 assert not fd.read(1)
 return out,git


def sources_graph(d,sources):
 iv=d['inventory']; mods={v['module']:p for p,v in iv.items()};assert len(mods)==len(iv)==1137
 ma=re.compile(rb'^module[ \t]+([\w.]+)',re.M);im=re.compile(rb'^import[ \t]+(?:public[ \t]+)?([\w.]+)',re.M)
 edges=0
 for p,v in iv.items():
  b=sources[p];m,=ma.findall(b);ii=list(dict.fromkeys(x.decode() for x in im.findall(b)));assert m.decode()==v['module'] and ii==v['imports']
  direct=sorted(mods[x] for x in ii if x in mods); edges+=len(direct)
  assert direct==v['dependencies'] and sorted(set(direct)|{a for q in direct for a in iv[q]['transitive']})==v['transitive']
  assert d['history']['orphan']['module'] not in ii and p!=d['history']['orphan']['path']
 assert edges==14068
 f=d['frozen']; assert d['census']==[1,2,0,0,0,1,0] and len(f['protectedModuleHashes'])==6 and len(f['holeStatements'])==4
 for p,h in f['protectedModuleHashes'].items():assert H(sources[p])==h,p
 for h in f['holeStatements'].values():assert h['declarationVerbatim'].encode() in sources[h['path']] and H(h['declarationVerbatim'].encode())==h['declarationSHA256']
 return dict(nodes=len(iv),edges=edges)


def scope(a,z,first,last,pos,get,ledger,stats):
 dirname=z['scopeDirectory']; keys=lambda suffix:get(dirname+'/'+suffix);a0=keys('AUTHORIZATION.json'); t0=keys('CONTROLLER-TERMINAL.json');pp=keys('PREFIX-PROPOSAL.json'); t=J(t0);c=J(keys('CUSTODY-OWNED.json')); b=J(keys('ACTUAL-FIRST-BARRIER.json'));s=J(keys('SEGMENT.json')); dates=J(keys('TARGET-DATES.json'))
 assert J(a0)==a and (H(a0),H(t0),H(pp))==(z['authority'],z['terminal'],z['proposal']) and a['proposalSHA256']==H(pp)
 assert (a['first'],a['last'],a['packageSeparate'])==(first,last,pos==0) and t['completedWholeSegment'] and not t.get('failure') and (t['selected'],t['qualified'])==(last-first+1+(pos==0),last-first+1)
 assert c['pid']==c['detachedGroup']==c['session']==t['controllerPID'] and c['grantAuthority']==H(a0) and c['prefixProposal']==H(pp) and c['env']==stats['env']
 assert a['receivedUTC']<=c['utc']<=b['utc'] and b['remainingSeconds']>b['quoteSeconds']+b['initialAdmitOverheadMarginSeconds'] and min(b['freeBytes'].values())>=7*G
 rows=stats['events']; assert b['utc']<=rows[pos]['start']<=rows[last]['end']<=t['utc']<=a['nativeCutoff']
 assert s['units']==[r['unit'] for r in rows[pos:last+1]] and (len(dates['dated']),dates['packageNoDate'])==(sum(x['dated'] for x in rows[pos:last+1]),pos==0)
 for k,rel in [('preflightSHA256','PREFIX-PREFLIGHT.json'),('segmentSHA256','SEGMENT.json'),('dateManifestSHA256','TARGET-DATES.json')]:assert H(keys(rel))==a[k]
 for r in rows[pos:last+1]:
  u=r['unit']; r0=J(get(u+'.receipt.json'));sp=J(get(u+'.spawn.json')); pre=J(get(u+'.prespawn.json')); primary=J(get(u+'.primary.json'))
  assert r0['authority']==H(a0) and sp['nativeDirectParentPID']==c['pid'] and pre['controllerPID']==c['pid']
  assert pre['utc']<=sp['startUTC']<=sp['createdUTC']<=primary['exitObservedUTC']<=primary['endUTC']<=r['end']
  assert min(pre['admission']['freeBytes'].values())>=7*G and pre['admission']['remainingSeconds']>=pre['admission']['minimumForecastSeconds']+pre['admission']['drainReserveSeconds']
  if r['dated']:
   dt=J(get(u+'.mtime-trigger.json'));rt=J(get(u+'.mtime-restore.json'));rf=J(get(u+'.final-restore.json'))
   assert pre['targetDateJournal']==H(get(u+'.mtime-trigger.json')) and dt['capturedUTC']<=pre['utc'] and primary['endUTC']<=rt['utc']<=rf['utc']<=r['end']
   assert (dt['originalMtimeNs'],dt['originalAtimeNs'])==(dt['sourceActual']['mtimeNs'],dt['sourceActual']['atimeNs']);assert rt['layer']=='native finally' and rf['layer']=='controller finally'
 assert t['ledgerEndSHA256']==H(b''.join(ledger[:last+1] if first<628 else ledger[pos:last+1]))
 if first>=628:
  wt=J(keys('DIRECT-CONTROLLER-WAIT.json'));ds=J(keys('DISPATCHER-SPAWN.json'))
  assert wt['terminalSHA256']==H(t0) and wt['custodySHA256']==H(keys('CUSTODY-OWNED.json')) and wt['stdoutSHA256']==H(keys('CONTROLLER.log')) and wt['approvalSHA256']==H(a0)==ds['authoritySHA256']
  assert wt['pid']==c['pid'] and wt['launcherPID']==c['parent']==ds['pid'] and a['receivedUTC']<=ds['beforePopenUTC']<=ds['utc']<=c['beforePopenUTC']<=c['utc'] and t['utc']<=wt['utc']
  assert wt['directWaitExit']==0 and wt['knownDirectWait'] and wt['ownControllerGroupDrained'] and not wt['probeProblem'] and t['fullComplete'] and t['combinedLedgerSHA256']==H(b''.join(ledger)) and c['argv'][-1]==H(a0)==ds['argv'][-1]
  assert a['previousAcceptedOutsideHOLD']==HOLD and a['priorReceiptPrefix']==PREFIX and a['priorTerminalSHA256']==TERMINAL and a['originalSourceReview']==REVIEW
  assert a['scopeDirectory']==c['argv'][-2]==ds['argv'][-2] and Path(a['scopeDirectory']).name==dirname
  assert a['dispatchSHA256']==H(get('dispatch.py')) and a['rehearsalSHA256']==H(get('SMOKE-RESULT.json')) and J(get('SMOKE-RESULT.json'))['passed'] and a['livePreflightSHA256']==H(get('LIVE-PREFLIGHT.json'))
 return t


def verify(root,repo):
 idx=J((root/'PORTABLE-INDEX.json').read_bytes()); disp=J((root/'FULL-DISPOSITION.json').read_bytes())
 assert idx['sourceSeal']==SEAL and idx['source']==SRC and idx['tree']==TREE and idx['sourceTree']==STREE
 for n,x in idx['standalone'].items():need((root/safe(n)).read_bytes(),x)
 pf=root/'R49a-HOLD'; hp=(pf/'FINAL-PROPOSAL.json').read_bytes(); assert H(hp)==HOLD
 hout=J(hp); hm0=(pf/'RAW-MANIFEST.json').read_bytes(); hm=J(need(hm0,hout['outsideExactFiles']['RAW-MANIFEST.json'])); assert hm['noTTCOrTTM']
 pref=stream(pf,hm['streams'],hm['aliases'])
 def pa(k):v=hm['aliases'][k];return need(pref[v['member']],v)
 more={k:v for k,v in idx['aliases'].items() if v['kind']=='suffix-payload'}
 s0=stream(root,idx['suffixStreams'],more); assert not set(pref)&set(s0),'digest duplicated across streams'
 d=J(pa('FULL-PLAN.json')); assert H(pa('FULL-PLAN.json'))==PLAN and d['proofUnits']==d['proofAttempts']==0
 src,git=git_src(repo,d['inventory'],d['seededPackage'])
 assert not git('diff','--name-only','452420c7',SEAL,'--','src/','dgamma.ipkg')
 assert git('rev-parse',SEAL+':src/DGamma/CP3.idr').decode().strip()=='eeaa70aa4414648bb2a1173d58244267997d16d7'
 assert H(src['src/DGamma/CP3StatementChecks.idr'])=='4f6fee4bd1d937a7836d7ce61ed7c91e782f6ed82b3766a7164b7f4316659fab'
 def sa(k):
  v=idx['aliases'][k]; kind=v['kind']
  if kind=='suffix-payload':b=s0[v['member']]
  elif kind=='reuse-prefix':b=pref[v['member']]
  else:assert kind=='sealed-source';b=src[v['path']]
  return need(b,v)
 for k in idx['aliases']:sa(k)
 origin=[p for p in d['assetPins'] if p.endswith('/dgamma-l2r39/overlay.json')]; (overlay_path,)=origin
 b=sa('current-entry-reference/authorized-warning-negative-overlay.json'); assert H(b)==d['assetPins'][overlay_path]['sha256']
 overlay=J(b); assert overlay['negativeBodies']==d['qualification']['negativeBodies'] and overlay['warning']==d['qualification']['warningBodies']
 for path,x in d['assetPins'].items():
  marker='/dgamma-lane2/'
  if marker in path:
   short=path.split(marker,1)[1]; assert H(git('show',SEAL+':'+short))==x['sha256'],short
 oldfronts=hout['outsideExactFiles']; assert (len(oldfronts),sum(x['bytes'] for x in oldfronts.values()),len(hm['streams']),len(pref),len(hm['aliases']))==(10,30532984,4,6919,7552)
 for k,v in oldfronts.items():
  if k in hm['streams']:assert v=={a:hm['streams'][k][a] for a in ('bytes','sha256')}
  else:need(hm0 if k=='RAW-MANIFEST.json' else pa(k) if k in hm['fronts'] else sa('R49a/signed-front/'+k),v)
 oldraw=pa('NATIVE-LEDGER.jsonl'); newraw=sa('NATIVE-LEDGER.jsonl'); allraw=oldraw+newraw
 assert H(oldraw)==PREFIX and H(allraw)==disp['combinedLedgerSHA256'] and H(newraw)==disp['suffixLedgerSHA256']
 assert H(pa('prefix-D626-D627/CONTROLLER-TERMINAL.json'))==TERMINAL and H(pa('dispatch.py'))==OLD_DISPATCH and H(pa('R49-HOUSE-SOURCE-REVIEW.md'))==REVIEW
 dr=J(sa('R49a/unsubmitted/RAW-MANIFEST.json')); draft=sa('R49a/unsubmitted/FINAL-PROPOSAL.json'); assert H(draft)==hout['unsubmittedPresentationDraft'];dp=J(draft)
 need(sa('R49a/unsubmitted/RAW-MANIFEST.json'),dp['outsideExactFiles']['RAW-MANIFEST.json']);need(sa('R49a/unsubmitted/PORTABLE-VERIFIED.json'),dp['outsideExactFiles']['PORTABLE-VERIFIED.json'])
 assert dr['streams']==hm['streams'] and dr['fronts']==hm['fronts'] and set(dr['aliases'])-set(hm['aliases'])=={'PACKAGING-FINAL.stdout.log','PACKAGING-FINAL.stderr.log'}
 assert all(v==dr['aliases'][k] for k,v in hm['aliases'].items()) and all(dr['aliases'][k]['sha256']==H(b'') for k in dr['aliases'].keys()-hm['aliases'].keys())
 for ln in sa('R49a/reference/ENTRY-REFERENCE-SHA256.txt').decode().splitlines():
  h,p=ln.split(maxsplit=1);assert h==H(pa('entry-reference/'+Path(p).name))
 # Full independent raw replay on the plan (does not need live cache).
 get=lambda k:sa(k) if k in idx['aliases'] else pa(k)
 st,live,clocks=replay.replay(d,allraw,get);actual=st['actual']; pkg=d['seededPackage'];iv=d['inventory'];rows=disp['rows']; ledger=allraw.splitlines(keepends=True)
 assert (len(ledger),actual['starts'],len(live),actual['POS'],actual['exactNEG'],actual['oldBROKEN'],actual['dualRestores'],actual['PACKAGE'])==(779,779,946,739,36,3,742,1)
 assert actual==disp['combinedStats'] and not st['errors'] and len(st['events'])==779
 pre=J(pa('DISPOSITION.json'));assert pre['qualifiedResearch']==627 and pre['actualStarts']==628 and pre['liveCurrent']==795 and pre['outsideHOLD'] and pre['native']['actual']==disp['originalPrefixStats']
 assert len(newraw.splitlines())==151 and all(st['events'][i]['unit']==f'D{i}' and st['events'][i]['status']==replay.POS and st['events'][i]['dated'] for i in range(628,779))
 assert sources_graph(d,src)==disp['graph'] and set(rows)==set(iv)
 for l,j in zip(st['events'],[pkg,*d['runOrder']],strict=True):
  p=j['path']; assert get(j['unit']+'.source')==src[p];
  if j is not pkg:assert rows[p]['receipt']==l['receipt'] and rows[p]['ordinal']==j['ordinal']
 assert sum(v['actualStatus']=='standing-documentary-exclusion' for v in rows.values())==152 and sum(p not in live for p in rows)==191
 for p,v in rows.items():
  assert (v['sourceSHA256'],v['sourceIdentity'],v['classification'])==(iv[p]['sha'],clocks[p],iv[p]['planned']) and v['liveGeneration']==live.get(p)
  if p in live:assert v['physicalPair']==live[p]['pair']
  elif v['actualStatus']=='standing-documentary-exclusion':assert v['physicalPair'] is None
 for fe,x in d['history']['portableGit'].items():
  b=need(git('show',SEAL+':'+fe),x);assert hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()==x['blob']
 assert d['history']['exceptionHistory']['P09']['neverImport'] and d['history']['orphan']['notTrackedNotImportable'] and not disp['V'] and not disp['proofDeclarations']
 stats=st|{'env':d['env']}; before=''; scopes=disp['scopes']; assert len(scopes)==5 and scopes[:4]==pre['scopes']
 for z,(first,last) in zip(scopes,[(1,486),(487,600),(601,625),(626,627),(628,778)],strict=True):
  d0=z['scopeDirectory']; a=J(get(d0+'/AUTHORIZATION.json')); assert before<a['receivedUTC']; t=scope(a,z,first,last,0 if first==1 else first,get,ledger,stats);before=t['utc']
  if first<628:
   ds=J(pa(d0+'/DISPATCH-AUTHORIZATION.json'));assert ds['dispatchSHA256']==OLD_DISPATCH and ds['immutableBefore']==z['authority'] and a['proposalSHA256']==ds['proposal'] and a['receivedUTC']<=ds['utc']
   if first==1:assert H(pa(d0+'/LEGACY-WRAPPER-PRESTART.json'))==ds['refusalSHA256'] and J(pa(d0+'/LEGACY-WRAPPER-PRESTART.json'))['nativeStarts']==0
 assert disp['ownedCompilersAtReadback']==0 and disp['completedEligibleFull'] and not disp['historicalPaperFull'] and disp['liveCount']==len(live)
 return dict(verified=True,eligibleResearch=778,combinedNativeStarts=779,liveFreshPlusSeeds=946,combinedLedgerSHA256=H(allraw),exactPrefixFrontBytes=hout['outsideExactBytes'],prefixMembers=len(pref),prefixAliases=len(hm['aliases']),suffixMembers=len(s0),suffixAliases=len(idx['aliases']),exactSourcePaths=len(src),gitHistoricalPins=len(d['history']['portableGit']),scopes=len(scopes),combinedStats=actual,peak=st['peak'])


if __name__=='__main__':
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('evidence',type=Path);p.add_argument('--repo',type=Path,required=True); a=p.parse_args();print(json.dumps(verify(a.evidence,a.repo),indent=2,sort_keys=True))

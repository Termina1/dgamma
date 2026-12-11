#!/usr/bin/env python3
"""Read an outside proposal or sealed front directory; verify bytes and alias reconstruction without native caches."""
import argparse, collections, hashlib, io, json, pathlib, re, subprocess, tarfile
P=pathlib.Path

def H(b):return hashlib.sha256(b).hexdigest()
def J(b):return json.loads(b)
def check(b,p):assert (len(b),H(b))==(p['bytes'],p['sha256']),p;return b
def safe(s):return bool(s) and not P(s).is_absolute() and '..' not in P(s).parts and P(s).suffix.lower() not in {'.ttc','.ttm','.pyc'}
def run(root,repo,proposal=None):
 ge=lambda c,p:subprocess.check_output(['git','show',c+':'+p],cwd=repo)
 def local(f):assert safe(f) and not (root/f).is_symlink();return (root/f).read_bytes()
 if proposal is not None:
  for k,v in proposal['exactFiles'].items():
   z=check(local(k),v); assert hashlib.sha1(f'blob {len(z)}\0'.encode()+z).hexdigest()==v['gitBlobOID']
 front=J(local('PORTABILITY-INDEX.json')); orig=front['r46a']; suf=front['r46b']; op=J(check(local(orig['originalProposalPath']),orig['originalProposal'])); oi=J(check(local(orig['originalPortabilityPath']),orig['originalPortability']));
 assert H(local(orig['originalProposalPath']))=='b276c8452684d6efb5ce70234fb27ec03d3fe90bfdc1669ea0977c9a1b9b1371' and not op['summary']['qualifiedFull']
 data={}; locations={}; stats={}
 def archives(tag, streams):
  loc={}; n=0; ns=0; by={};
  for part,a in streams.items():
   ap=a['archive'];mp=a['manifest'];aa=check(local(ap),a); mb=local(mp); assert H(mb)==a['manifestSHA256']; m=J(mb); ls=m['logicalLocations']; tab=m['memberNamesAndSHA256']; assert m['noTTCOrTTM'] and (len(tab),len(ls))==(a['members'],a['aliases']); assert set(tab)=={'INDEX.json',*(v['member'] for v in ls.values())}
   for k,v in ls.items():
    assert safe(k) and v['member']=='payload/'+v['sha256'] and v==tab[v['member']] and k not in loc;loc[k]=dict(part=part,**v)
   seen=set()
   with tarfile.open(fileobj=io.BytesIO(aa),mode='r|gz') as t:
    for z in t:
     assert z.isfile() and z.name not in seen; seen.add(z.name); b=t.extractfile(z).read();check(b,tab[z.name]);
     if z.name=='INDEX.json':assert J(b)['logicalFiles']==ls and H(b)==m['archiveLogicalManifestSHA256']
     else:
      h=tab[z.name]['sha256'];assert h not in data,(tag,z.name,'duplicate archive content');data[h]=b;by[h]=(tag,ap,z.name)
   assert seen==set(tab); n+=len(seen);ns+=len(aa)
  stats[tag]=dict(bytesCompressed=ns,members=n,aliases=len(loc),archives=len(streams));return loc,by
 la,a_by=archives('R46a',oi['newStreams']); assert la==oi['newLogicalLocation'] and (len(la),stats['R46a']['members'])==(op['rawAliases'],op['rawMembers']); lb,b_by=archives('R46b',suf['newStreams']);
 for k,v in suf['reuseR46a'].items():assert safe(k) and v['sha256'] in a_by and check(data[v['sha256']],v) is not None and v['locator']==list(a_by[v['sha256']]) and k not in lb
 for k,v in suf['gitAliases'].items():assert safe(k) and v['commit']==front['sourceSeal'] and check(ge(v['commit'],v['path']),v) is not None and k not in lb and k not in suf['reuseR46a']
 locations={'R46a':la, 'R46b':lb|suf['reuseR46a']|suf['gitAliases']}
 def get(tag,k):
  v=locations[tag][k];return check(ge(v['commit'],v['path']) if 'commit' in v else data[v['sha256']],v)
 # This reconstructs the original exact 36 front files even though three are shipped only as content aliases.
 for name,p in op['exactFiles'].items():
  if name in orig['frontAsAlias']:b=get('R46a',orig['frontAsAlias'][name]);
  elif name=='PORTABILITY-INDEX.json':b=local(orig['originalPortabilityPath'])
  else:b=local(name)
  check(b,p)
 assert len(op['exactFiles'])==36 and sum(p['bytes'] for p in op['exactFiles'].values())==31380092
 plan=J(get('R46a','FULL-PLAN.json')); z=J(local('FULL-DISPOSITION.json')); assert (plan['sourceSeal'],plan['tree'],plan['paths'],plan['edges'])==(front['sourceSeal'],front['tree'],1121,13698) and len(z['rows'])==1121
 oa=get('R46a','NATIVE-LEDGER.jsonl'); ob=get('R46b','NATIVE-LEDGER.jsonl') if 'NATIVE-LEDGER.jsonl' in locations['R46b'] else b''; assert (H(oa),H(oa+ob))==(z['originalLedgerSHA256'],z['combinedLogicalLedgerSHA256']); assert not ob or H(ob)==z['suffixLedgerSHA256']
 assert H(get('R46a','FULL-PLAN.json'))==z['planSHA256'] and H(get('R46a','D-PACKAGE.receipt.json'))==front['packageReceiptSHA256']
 ledger=[J(x) for x in (oa+ob).splitlines()]; assert len(ledger)==560+len(ob.splitlines());
 iv=plan['inventory']; seed=plan['seededPackage'];live={p:plan['initialHistoricalLive'][p] for p in seed['allPred']}; clocks={p:v['sourceIdentity'] for p,v in iv.items()}|{seed['path']:seed['sourceIdentity']}; exception,=plan['exactCommonSeedExceptions']
 pos='fresh own positive PASS'; neg='fresh expected-negative contract PASS'; broken='fresh own BROKEN'; build=re.compile(rb'^[ \t]*(?:\d+/[ \t]*\d+:[ \t]*)?Building\b[ \t]+([^\r\n]+)\r?\n?',re.M)
 oldest=lambda pair:min(v['identity'][3] for v in pair);newest=lambda pair:max(v['identity'][3] for v in pair)
 tallies=collections.Counter();last_end='';last_ns=0
 for i,l in enumerate(ledger):
  j=plan['runOrder'][i-1] if i else plan['seededPackage']; u=j['unit'];tag='R46a' if i<=559 else 'R46b'; f=lambda ext:get(tag,u+ext); assert l['unit']==u and l['path']==j['path'];
  rec=J(f('.receipt.json')); assert H(f('.receipt.json'))==l['receipt'] and H(f('.source'))==j['sourceSHA256']==rec['sourceSHA256'] and rec['authority'];
  assert (rec['passed'],rec['didSpawn'],rec['start'],rec['end'])==(l['passed'],l['didSpawn'],l['start'],l['end']);
  pre=J(f('.preflight.json')); p=j['path'];k=j['planned'];dp=pre['allDependencyPins'];assert list(dp)==j['allPred'] and H(f('.preflight.json'))==rec['preflightSHA256'] and rec['beforeSource']==pre['sourceIdentityBefore']==clocks[p];
  if rec['didSpawn']:
   pr=J(f('.primary.json')); raw=f('.log');stderr=f('.stderr'); assert H(raw)==pr['rawSHA256'] and H(stderr)==pr['stderrSHA256'] and H(f('.rss.jsonl'))==pr['traceSHA256'];assert H(f('.prespawn.json'))==rec['prespawnSHA256'] and J(f('.spawn.json'))==pr['construction'];
   assert pr['startUTC']==rec['start'] and last_end<=pr['startUTC'] and last_ns<=pr['startNs'];last_end=rec['end'];last_ns=pr['endNs'];
  if rec['passed']:
   now=rec['sourceFinalIdentity']; before=clocks[p];assert all(now[x]==before[x] for x in before if x!='ctimeNs' or not j['force']);clocks[p]=now
   assert rec['didSpawn'] and pr['exit']==(1 if k in (neg,broken) else 0) and pr['ownGroupDrained'] and not pr['error'] and pr['construction']['argv']==j['argv'] and pr['construction']['env']==plan['env'] and pr['rssGuardKiB']==j['rssGiB']<<20
   if j['force']:
    t=J(f('.mtime-trigger.json')); assert t==rec['date'] and [H(f(ext)) for ext in ('.mtime-restore.json','.final-restore.json')]==rec['restores']
    for ext in ('.mtime-restore.json','.final-restore.json'):
     restore=J(f(ext)); assert restore['restoredExactTimes'] and restore['sourceSHA256']==j['sourceSHA256'] and all(restore['afterIdentity'][x]==t['sourceActual'][x] for x in ('atimeNs','mtimeNs','dev','ino','bytes','mode'))
   else:assert not rec['date'] and not rec['restores']
   tp=rec['usableTargetPair']; boundary=oldest(tp) if k==pos else pr['startNs']; ar='research' if i else 'package'
   for dep,pe in dp.items():
    x=live[dep]; assert pe==x|dict(sourceIdentity=clocks[dep],immutableSeed=bool(x.get('inherited',False))) and x['end']<rec['start'] and oldest(x['pair'])>=clocks[dep]['mtimeNs'] and newest(x['pair'])<=boundary; tallies[ar+'InputPhysicalAndCompletion']+=1
    for a0 in iv[dep]['transitive']:
     y=live[a0]; inherited=x.get('inherited') and y.get('inherited'); assert a0 in dp and (y['end']<=x['end'] if inherited else y['end']<x['end']);tallies[ar+'Recursive']+=1
     if newest(y['pair'])>oldest(x['pair']):
      assert inherited and x['end']==y['end'] and (dep,a0,x,y)==(exception['path'],exception['dependency'],exception['pair'],exception['dependencyPair']);tallies['researchExceptionReferences' if i else 'packageException']+=1
   if i:
    assert build.findall(raw)==[f"{iv[p]['module']} ({pr['construction']['cwd']}/{p})".encode()] and not build.findall(stderr)
    body=build.sub(b'',raw)+stderr; assert H(body)==rec['bodySHA256']; q=plan['qualification'];
    if k==pos:
     warn=q['warningBodies'].get(p);assert body==(warn['exactUTF8'].encode() if warn else b'') and len(tp)==2 and all(max(pr['startNs'],rec['date']['triggerMtimeNs'])<=part['identity'][3]<=pr['endNs'] for part in tp)
     live[p]=dict(invocation=j['unit'],end=rec['end'],pair=tp,sourceSHA256=j['sourceSHA256']);
    elif k==neg:
     n=q['negativeBodies'][p];assert (len(body),H(body))==(n['nativeBodyBytes'],n['nativeBodySHA256']) and tp is None
    elif k==broken:assert body==q['qualifiedBroken'][p]['diagnostic'].encode() and tp is None
    else:raise AssertionError(k)
   else:assert not raw and not stderr and not tp and rec['noPackageBuildWrites'] and len(dp)==207
  if z['qualifiedFull']:assert l['passed'] and l['didSpawn'] and z['events'][i]['receipt']==l['receipt']
 assert all(z['actualStats'][key]==num for key,num in tallies.items())
 if z['qualifiedFull']:assert (len(ledger),z['freshPrefix'],z['seedCount'])==(763,762,207) and all(f'D{i}.receipt.json' in locations['R46b'] for i in range(560,763));
 r43=oi['preservedR43'];assert H(ge(r43['commit'],r43['path']))==r43['sha256'];
 for a in oi['preservedR44R45'].values():assert H(ge(a['commit'],a['manifest']))==a['manifestSHA256'] and H(ge(a['commit'],a['archive']))==a['sha256']
 r39=oi['originalR39Archive'];assert H(ge(r39['commit'],r39['path']))==r39['sha256'];
 assert suf['logicalFiles']==len(locations['R46b']);stats['R46b'].update(reusedOld=len(suf['reuseR46a']),gitAliases=len(suf['gitAliases']),logicalTotal=len(locations['R46b']));
 print(json.dumps(dict(verified=True,qualifiedFull=z['qualifiedFull'],ledger=len(ledger),dispositionRows=len(z['rows']),originalR46FrontReconstructed=36,uniquePayloads=len(data),streams=stats,portableChronology=tallies,combined=z['combinedLogicalLedgerSHA256']),sort_keys=True));return stats

def main():
 a=argparse.ArgumentParser();a.add_argument('front',type=P);a.add_argument('--repo',type=P,default=P.cwd());a.add_argument('--proposal',type=P);p=a.parse_args();run(p.front,p.repo,None if p.proposal is None else J(p.proposal.read_bytes()))
if __name__=='__main__':main()

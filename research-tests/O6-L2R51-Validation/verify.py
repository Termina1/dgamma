#!/usr/bin/env python3
"""Compiler-free L2R51 portable raw readback; use on the proposed or sealed evidence directory."""
import argparse, hashlib, json, pathlib, re, subprocess, tarfile

sha=lambda x:hashlib.sha256(x).hexdigest()

def filehash(p):
 with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()

def main(root,repo):
 load=lambda f:json.loads(f.read_bytes()); git=lambda *a:subprocess.check_output(['git',*a],cwd=repo)
 m=load(root/'PORTABLE-INDEX.json'); disposition=load(root/'DISPOSITION.json'); arc=root/'RAW-EVIDENCE.tar.gz';assert filehash(arc)==m['archive']['sha256'] and arc.stat().st_size==m['archive']['bytes']
 saved={}
 with tarfile.open(arc,'r|gz') as f:
  for x in f:
   assert x.isreg() and re.fullmatch(r'payload/[0-9a-f]{64}',x.name) and x.name not in saved
   payload=f.extractfile(x).read(); assert x.name=='payload/'+sha(payload) and x.size==len(payload)
   saved[x.name]=payload
 assert len(saved)==m['archive']['members'] and set(saved)=={x['member'] for x in m['logical'].values()}
 def read(k):
  x=m['logical'][k];data=saved[x['member']];assert (len(data),sha(data))==(x['bytes'],x['sha256']);return data
 for k in m['logical']:read(k)
 head=disposition['head'];assert git('rev-parse',head+'^{tree}').decode().strip()==disposition['tree'] and m['source']==head
 diff=read('IMMUTABLE-SOURCE.diff');assert sha(diff)==m['sourceDiffSHA256'];assert diff==git('diff','--no-ext-diff','--binary',disposition['tracking'],head,'--')
 nodes={k:read('committed-source/'+k) for k in m['sourcePaths']};assert all(git('show',head+':'+p)==b for p,b in nodes.items())
 led=read('jobs/LEDGER.jsonl');assert sha(led)==disposition['nativeLedger']; rows=list(map(json.loads,led.splitlines())); prev=None; phases={}; traces=0
 for row in rows:
  p=row['path']; u=row['unit']; here=lambda x:read('jobs/'+u+'/'+x); j=lambda x:json.loads(here(x))
  p0=j('native.primary.json'); st=j('prespawn.json'); sp=j('native.spawn.json'); r=j('receipt.json'); a=j('cache.before.json'); b=j('cache.after.json'); argv=j('preflight.json')['job']['argv']; raw=here('native.log'); err=here('native.stderr'); rs=here('native.rss.jsonl'); traces+=len(rs.splitlines());
  assert all(row[k]==r[k] for k in ('mode','unit','path','passed','exit','start','end','sha256','authority','primary','cacheBefore','cacheAfter'))
  assert sha(here('receipt.json'))==row['receipt'] and sha(here('native.primary.json'))==row['primary'] and sha(here('cache.before.json'))==row['cacheBefore'] and sha(here('cache.after.json'))==row['cacheAfter']
  assert row['started'] and p0['directPopenReturned'] and p0['knownDirectWait'] and p0['ownGroupDrained'] and p0['exit']==row['exit'] and p0['exit'] is not None
  assert sp['lane']=='lane2' and sp['constructiveAuthentication'] and sp['nativeDirectParentPID']==sp['monitorPID']
  assert (p0['rawSHA256'],p0['stderrSHA256'],p0['traceSHA256'])==(sha(raw),sha(err),sha(rs));assert sp==p0['construction'] and sp['preSpawnTicket']==sha(here('prespawn.json')) and argv==sp['argv']==st['argv']
  assert p0['startUTC']==row['start'] and p0['endUTC']<=row['end'] and (prev is None or prev['end']<row['start']);prev=row
  assert p0['sampleAttempts']==len(rs.splitlines()) and p0['rssGuardKiB']==48*(1<<20) and (p0['peakSampledTreeRSSKiB'] or 0)<p0['rssGuardKiB'] and (p0['maxGapBetweenAttemptsSeconds'] or 0)<=1
  pre=j('preflight.json'); all_pred=pre['job']['allPred']; assert set(pre['pred'])==set(all_pred)
  for dep,v in pre['pred'].items():
   assert v['pin']['end']<row['start'] and len(v['pin']['pair'])==2
   assert v['source']['mtimeNs']<=min(x['identity'][3] for x in v['pin']['pair'])
  assert sha(here('candidate.source'))==row['sha256']; pkg=p=='dgamma.ipkg'; mod=j('preflight.json')['job']['module']
  realdiff={x for x in (a.keys()|b.keys()) if a.get(x)!=b.get(x)}
  if pkg:assert not realdiff and not mod and not row['dated']
  else:
   parent='build/ttc/2025081600/'+mod.rsplit('.',1)[0].replace('.','/');peer='build/ttc/2025081600/'+mod.replace('.','/');assert realdiff<={parent,peer+'.ttc',peer+'.ttm'}
   if parent in realdiff:assert a[parent][:2]==b[parent][:2] and a[parent][-1]==b[parent][-1]
  if row['passed']:
   assert p0['exit']==0 and not p0['error'] and not err;bd=re.fullmatch(rb'[ \t]*(\d+)/[ \t]*(\d+):[ \t]+Building[ \t]+([^\r\n]+)\r?\n',raw) if not pkg else None
   assert (pkg and raw==b'') or bd and bd[1]==bd[2] and bd[3]==f'{mod} ({sp["cwd"]}/{p})'.encode()
   assert here('candidate.source')==git('show',row['head']+':'+p)
   bind=j('binding.json');assert bind['receipt']==row['receipt'] and sha(here('binding.json'))==row['binding'] and bind['head']==row['head']
   if row['mode']=='proof':
    assert git('rev-list','--parents','-1',row['head']).decode().split()==[row['head'],row['parent']]
    assert git('diff','--name-only',row['parent'],row['head']).decode().splitlines()==[p]
   else:assert row['parent']==head==row['head']
   if not pkg:
    fresh=r['targetAfter']; assert len(fresh)==2 and bind['pin']['pair']==fresh
    first_native=min(x['identity'][3] for x in fresh); assert all(max(x['identity'][3] for x in v['pin']['pair'])<=first_native for v in pre['pred'].values())
   if row['mode']=='validate' and not pkg:
    assert row['dated'] and r['sourceBefore']['mtimeNs']==r['sourceAfter']['mtimeNs'] and all(j('date.restore'+str(i)+'.json')['restoredExactTimes'] and sha(here('date.restore'+str(i)+'.json'))==r['restores'][i-1] for i in (1,2))
  elif row['mode']=='proof':assert j('revert.json')['naturalRevert']
  t=phases.setdefault(row['mode'],{'native':0,'pass':0,'reject':0,'package':0});t['native']+=1;t['pass']+=row['passed'];t['reject']+=not row['passed'];t['package']+=pkg
 g1=json.loads(read('control-holds/A-BOARD-CLI.json'));assert not g1['native'] and not g1['sourceWrite'] and not g1['date'];
 assert disposition['incrementalComplete'] and disposition['separatePackageQualified'] and phases['validate']['package']==1
 drows=[r for r in rows if r['mode']=='validate']; assert drows[0]['path']=='dgamma.ipkg' and set(x['path'] for x in drows[1:])==set(disposition['DRequired'])==set(disposition['DQualified'])==set(nodes)
 assert len(drows)==len(nodes)+1 and all(r['passed'] for r in drows)
 assert sha(read('SOURCE-REVIEW.md'))==m['currentSourceReview']['verdictSHA256']
 full_review=read('REGULAR-REVIEW.diff');assert full_review==git('diff','--no-ext-diff','--binary',m['historicalR49'],head,'--','*.idr')
 assert 'L2R50SiblingSchedule.idr' in full_review.decode() and 'L2R51ActualScheduleReplay.idr' in full_review.decode()

 print(json.dumps(dict(verified=True,source=head,tree=disposition['tree'],sourceDiff=m['sourceDiffSHA256'],archive=m['archive'],aliases=len(m['logical']),phases=phases,rssTraceRows=traces,distinctZeroNativeControlHold='A-BOARD-CLI', reviewSHA256=m['currentSourceReview']['verdictSHA256'])))

if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('evidence',type=pathlib.Path);p.add_argument('--repo',type=pathlib.Path,default=pathlib.Path.cwd());a=p.parse_args();main(a.evidence,a.repo)

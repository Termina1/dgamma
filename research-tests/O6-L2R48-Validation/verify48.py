#!/usr/bin/env python3
"""Stream-verify the R48 archive entirely without a native cache."""
import argparse, hashlib, json, re, tarfile
from pathlib import Path

def H(b):return hashlib.sha256(b).hexdigest()
def unique(kv):
 out={}
 for k,v in kv:
  assert k not in out,k;out[k]=v
 return out

def native_readback(logical, records):
 def data(rel):return records[logical[rel]['member']]
 def json0(rel):return json.loads(data(rel),object_pairs_hook=unique)
 counts={}; last_proof=None; last_terminal=None
 def digest(rel):return logical[rel]['sha256']
 build=re.compile(rb'^[ \t]*(?:\d+/[ \t]*\d+:[ \t]*)?Building\b[ \t]+([^\r\n]+)\r?\n?',re.M)
 for mode in ('proof','validate'):
  rows=[json.loads(line,object_pairs_hook=unique) for line in data(mode+'/LEDGER.jsonl').splitlines()]; assert all(row['mode']==mode for row in rows)
  for row in rows:
   u=row['unit']; stem=f'{mode}/{u}'; r=json0(stem+'.receipt.json'); ctl=json0(stem+'.custody.json'); term=json0(stem+'.terminal.json');
   assert term['terminal']==row and term['controller']==ctl['pid'] and row['receipt']==digest(stem+'.receipt.json') and (row['path'],row['passed'],row['parent'])==(r['path'],r['passed'],r['parent'])
   if row['didSpawn']:
    assert row['primary']==digest(stem+'.primary.json') and row['preflight']==digest(stem+'.preflight.json') and r['sha256']==digest(stem+'.source')
    p=json0(stem+'.primary.json'); born=json0(stem+'.spawn.json'); pre=json0(stem+'.preflight.json'); assert p['rawSHA256']==digest(stem+'.log') and p['stderrSHA256']==digest(stem+'.stderr') and p['traceSHA256']==digest(stem+'.rss.jsonl')
    assert p['startUTC']==r['start'] and p['directPopenReturned'] and p['construction']==born and born['preSpawnTicket']==digest(stem+'.prespawn.json') and born['lane']=='lane2' and born['nativeDirectParentPID']==ctl['pid'] and born['argv']==pre['argv'] and born['cwd']==pre['cwd'] and born['env']==pre['env']
    assert p['exit'] is not None and p['ownGroupDrained'] and (last_terminal is None or last_terminal < p['startUTC']);assert (p['maxGapBetweenAttemptsSeconds'] or 0)<=1 and (p['firstAttemptSeconds'] or 0)<=1
    last_terminal=term['utc']
   else: assert not row['passed'] and stem+'.spawn.json' not in logical
   if row['passed']:
    b=json0(stem+'.binding.json');assert b['receipt']==row['receipt'] and b['head']==row['head'] and row['binding']==digest(stem+'.binding.json')
    raw=data(stem+'.log'); assert p['exit']==0 and p['error'] is None and not build.sub(b'',raw) and not data(stem+'.stderr') and not r['drift']
    if row['path']=='dgamma.ipkg':
     assert mode=='validate' and not r['date'] and not r['restores'] and r['artifactBefore']==r['artifactAfter']==[] and not raw and r['counts']['inputChecks']==207
    else:
     assert len(build.findall(raw))==1 and build.findall(raw)[0].endswith(b' ('+pre['argv'][-1].encode()+b')'); pair=r['artifactAfter'];assert len(pair)==2 and all(p['startNs']<=x['identity'][3]<=p['endNs'] for x in pair) and pair!=r['artifactBefore']
     if mode=='proof':last_proof=b['head']
     else:
      t=json0(stem+'.mtime-trigger.json');a=[json0(stem+x) for x in ('.mtime-restore.json','.final-restore.json')];assert r['date'] and r['restores']==[digest(stem+x) for x in ('.mtime-restore.json','.final-restore.json')]
      for one in a:assert (one['restoredExactTimes'],one['mtimeNs'],one['atimeNs'],one['triggerJournalSHA256'])==(True,t['originalMtimeNs'],t['originalAtimeNs'],digest(stem+'.mtime-trigger.json'))
   elif mode=='proof' and row['mutated']:
    rev=json0(stem+'.revert.json'); assert rev['naturalRevert'] and rev['noPairBorrow'] and rev['receipt']==row['receipt'] and rev['restoredSHA']==(digest(stem+'.before') if stem+'.before' in logical else None)
  counts[mode]=dict(rows=len(rows),starts=sum(r['didSpawn'] for r in rows),recordedPasses=sum(r['passed'] for r in rows),rejects=sum(r['didSpawn'] and not r['passed'] for r in rows),prestarts=sum(not r['didSpawn'] for r in rows))
 result=json0('D-RESULT.json'); assert result['head']==last_proof and not result['proof']['custodyExcluded'] and result['proof']['stats']['passes']==counts['proof']['recordedPasses']
 assert counts['validate']['recordedPasses']==result['validation']['stats']['passes'];return counts

def verify(manifest,archive):
 with archive.open('rb') as f:actual=hashlib.file_digest(f,'sha256').hexdigest()
 m=json.loads(manifest.read_bytes(),object_pairs_hook=unique); assert actual==m['archiveSHA256'] and archive.stat().st_size==m['archiveBytes']; want=m['members']; logical=m['logicalFiles']; assert set(want)=={'INDEX.json',*(v['member'] for v in logical.values())}
 for rel,z in logical.items():
  p=Path(rel); assert not p.is_absolute() and '..' not in p.parts and p.suffix.lower() not in ('.ttc','.ttm','.pyc'); assert z['member']=='payload/'+z['sha256'] and all(z[k]==want[z['member']][k] for k in ('sha256','bytes'))
 seen=set(); records={}; required={v['member'] for rel,v in logical.items() if rel=='D-RESULT.json' or (rel.startswith(('proof/','validate/')) and rel.endswith(('LEDGER.jsonl','.receipt.json','.primary.json','.preflight.json','.spawn.json','.custody.json','.terminal.json','.revert.json','.binding.json','.mtime-trigger.json','.mtime-restore.json','.final-restore.json','.log','.stderr')))}
 with tarfile.open(archive,mode='r|gz') as t:
  for member in t:
   assert member.isfile() and member.name not in seen; z=want[member.name];assert member.size==z['bytes']; f=t.extractfile(member);seen.add(member.name)
   if member.name=='INDEX.json':
    b=f.read();assert H(b)==z['sha256'] and json.loads(b,object_pairs_hook=unique)=={k:m[k] for k in ('immutableSource','priorAuthority','logicalFiles')}
   elif member.name in required:
    b=f.read();assert H(b)==z['sha256'] and member.name=='payload/'+z['sha256'];records[member.name]=b
   else:assert hashlib.file_digest(f,'sha256').hexdigest()==z['sha256'] and member.name=='payload/'+z['sha256']
 assert seen==set(want)
 return dict(archiveSHA256=actual,archiveBytes=archive.stat().st_size,exactMembers=len(seen),logicalPaths=len(logical),immutableSource=m['immutableSource'],nativeReadback=native_readback(logical,records))
if __name__=='__main__':
 ap=argparse.ArgumentParser();ap.add_argument('manifest',type=Path);ap.add_argument('archive',type=Path); z=ap.parse_args();print(json.dumps(verify(z.manifest,z.archive),indent=2))

#!/usr/bin/env python3
"""Stream-verify an R47 portable evidence archive. No Idris or cache needed."""
import argparse,hashlib,json,re,tarfile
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
 counts={}; last_proof=None
 def digest(rel):return logical[rel]['sha256']
 for mode in ('proof','validate'):
  rows=[json.loads(line,object_pairs_hook=unique) for line in data(mode+'/LEDGER.jsonl').splitlines()]; assert all(row['mode']==mode for row in rows)
  for row in rows:
   u=row['unit'];stem=f'{mode}/{u}'; r=json0(stem+'.receipt.json'); assert row['receipt']==digest(stem+'.receipt.json') and (row['path'],row['passed'],row['parent'])==(r['path'],r['passed'],r['parent'])
   if row['didSpawn']:
    assert row['primary']==digest(stem+'.primary.json') and row['preflight']==digest(stem+'.preflight.json') and r['sha256']==digest(stem+'.source')
    p=json0(stem+'.primary.json'); assert p['rawSHA256']==digest(stem+'.log') and p['stderrSHA256']==digest(stem+'.stderr') and p['traceSHA256']==digest(stem+'.rss.jsonl')
    assert p['startUTC']==r['start'] and p['directPopenReturned'] and p['construction']['preSpawnTicket']==digest(stem+'.prespawn.json')
   if row['passed']:
    b=json0(stem+'.binding.json');assert b['receipt']==row['receipt'] and b['head']==row['head'] and row['binding']==digest(stem+'.binding.json')
    if mode=='proof': last_proof=b['head']
    elif row['path']=='dgamma.ipkg':
     assert not r['date'] and not r['restores'] and r['drift']==[] and r['artifactBefore']==r['artifactAfter']==[] and p['rawBytes']==p['stderrBytes']==0 and r['counts']['inputChecks']==207
    else:
     t=json0(stem+'.mtime-trigger.json');a=[json0(stem+x) for x in ('.mtime-restore.json','.final-restore.json')];assert r['date'] and r['restores']==[digest(stem+x) for x in ('.mtime-restore.json','.final-restore.json')]
     for one in a:assert (one['restoredExactTimes'],one['mtimeNs'],one['atimeNs'],one['triggerJournalSHA256'])==(True,t['originalMtimeNs'],t['originalAtimeNs'],digest(stem+'.mtime-trigger.json'))
  counts[mode]=dict(rows=len(rows),starts=sum(r['didSpawn'] for r in rows),recordedPasses=sum(r['passed'] for r in rows))
 result=json0('D-RESULT.json');qu=json0('CUSTODY-REPAIR.json'); assert result['head']==last_proof and qu['unqualifiedProof'] in result['proof']['custodyExcluded'] and result['proof']['stats']['passes']==counts['proof']['recordedPasses']-len(result['proof']['custodyExcluded'])
 assert counts['validate']['recordedPasses']==result['validation']['stats']['passes'];return counts

def verify(manifest,archive):
 with archive.open('rb') as f:actual=hashlib.file_digest(f,'sha256').hexdigest()
 m=json.loads(manifest.read_bytes(),object_pairs_hook=unique); assert actual==m['archiveSHA256'] and archive.stat().st_size==m['archiveBytes'];
 want=m['members']; logical=m['logicalFiles']; assert set(want)=={'INDEX.json',*(v['member'] for v in logical.values())}
 for rel,z in logical.items():
  p=Path(rel); assert not p.is_absolute() and '..' not in p.parts and p.suffix.lower() not in ('.ttc','.ttm','.pyc'); assert z['member']=='payload/'+z['sha256'] and all(z[k]==want[z['member']][k] for k in ('sha256','bytes'))
 seen=set(); records={}; required={v['member'] for rel,v in logical.items() if rel in ('D-RESULT.json','CUSTODY-REPAIR.json') or (rel.startswith(('proof/','validate/')) and rel.endswith(('LEDGER.jsonl','.receipt.json','.primary.json','.binding.json','.mtime-trigger.json','.mtime-restore.json','.final-restore.json')))}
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

#!/usr/bin/env python3
"""Compiler-free L2R17 mechanical verifier, adapted from L2R15 independent
verification contract. Imports NO check/commit runner. Recomputes source/log
hashes, own Building lines, TYPE-vs-inhabitant labels, budgets, source-commit
receipts, no-merge scope, seeded SupportSolution preservation and
archive contents. This is NOT the parent-owned mathematical reviewer.
RSS = maximum sampled RSS over command-matching idris2 processes.
"""
from pathlib import Path
import argparse,datetime,hashlib,json,re,subprocess,tarfile
ROOT=Path('/Users/vyacheslavshebanov/Work/dgamma-lane2');RAW=Path('/tmp/dgamma-l2r17')
PREFIX='research-tests/O6-L2R17-'
BASE='a9e789a9'
PRODUCTION='452420c73c59a6af2d204cafa6e722b3a0fff995'
V19='bfe2e8d506f2ca77f2e96086f61ed19cc2bde642'
SUPPORT='build/ttc/2025081600/DGamma/CP4SupportSolution.ttc'
def sha(data):return hashlib.sha256(data).hexdigest()
def git(*args):return subprocess.check_output(['git',*args],cwd=ROOT)
def decls(data):
 return set(re.findall(r'^(?:[01] )?([^\W\d]\w*)\s*:',data.decode(),re.M)+re.findall(r'^(?:record|data)\s+([A-Za-z_]\w*)',data.decode(),re.M))
def visibility_only(before,after,gate):
 assert sha(before)==gate['beforeSHA256'] and sha(after)==gate['afterSHA256']
 assert before.decode().count(gate['oldText'])==1
 assert after.decode()==before.decode().replace(gate['oldText'],gate['newText'])
 assert decls(before)==decls(after)
 return True

def bounded_requests(compiled,preflight,cap):
 requested=list(compiled)+list(preflight)
 assert len(set(requested))==len(requested)
 assert sorted(requested)==list(range(1,len(requested)+1))
 assert len(requested)<=cap
 return True

def type_status(record_or_data):
 return 'checked TYPE declaration; inhabitance reported separately' if record_or_data else 'checked TYPE expression; NOT an inhabitant'
def source_allowed(path,inventory):
 return path in inventory or bool(re.fullmatch(re.escape(PREFIX)+r'Sources/DGamma/L2R17\w+\.idr',path))
def record_valid(r,data,log,inventory):
 assert source_allowed(r['path'],inventory)
 assert sha(data)==r['sourceSHA256'] and r['transcript']==log
 assert '%default total' in data.decode()
 code='\n'.join(l.split('--')[0] for l in data.decode().splitlines() if not l.lstrip().startswith('|||'))
 assert not re.search(r'\b(?:believe_me|assert_total|partial|postulate)\b|\?[A-Za-z_]',code)
 if r['path'].startswith(PREFIX+'Sources/'):
  assert not re.search(r'\b(?:with|let)\b',code)
 assert all(l==l.rstrip() for l in data.decode().splitlines()) and data==data.rstrip()+b'\n'
 lines=re.findall(r'^\d+/\d+: Building .+$',log,re.M)
 pattern=r'^\d+/\d+: Building DGamma\.'+re.escape(Path(r['path']).stem)+r' \((?:'+re.escape(str(ROOT))+r'/)?'+re.escape(r['path'])+r'\)$'
 fresh=bool(re.search(pattern,log,re.M))
 assert lines==r['buildingLines'] and len(lines)==r['buildingCount'] and fresh==r['fresh']
 assert not r['expectedDiagnostic'] and not r['bundleSources']
 passed=fresh and len(lines)==1 and r['exit']==0 and 'Error:' not in log and not r['interrupted'] and not r['sourceMutationObserved']
 assert r['passed']==passed
 if r.get('deadlineInterrupted'):
  assert r['interrupted'] and not passed and r['end']>=r['deadlineStopUTC']
 assert r['command'][0]=='idris2' and r['command'][-2:]==['--check',str(ROOT/r['path'])]
 assert '--build' not in r['command'] and all('/Users/vyacheslavshebanov/Work/dgamma/' not in arg for arg in r['command'])
 assert r['targetMtimeTouch']['path']==str(ROOT/r['path'])
 assert r['rssLimitKiB']==(48 if r['declaredHeavy'] else 18)*1024*1024
 if r['maxSampleRSSKiB']>r['rssLimitKiB']:assert r['interrupted'] and not passed
 assert r['overlapTimestampsOnly']
 for x in r['separateCompilerObservations']:
  assert set(x)=={'firstObservedUTC','lastObservedUTC'}
  assert r['start']<=x['firstObservedUTC']<=x['lastObservedUTC']<=r['end']
 assert r['start']<=r['end']
 return passed

def frozen_state():
 baseline=json.loads((ROOT/'research-tests/O6-R205-POST-FROZEN-BASELINE.json').read_text())
 accepted=baseline['frozen']
 assert not git('diff','452420c7','--','src','dgamma.ipkg')
 cp3=git('hash-object','src/DGamma/CP3.idr').decode().strip()
 checks=sha((ROOT/'src/DGamma/CP3StatementChecks.idr').read_bytes())
 assert cp3==baseline['cp3Blob'] and checks=='4f6fee4bd1d937a7836d7ce61ed7c91e782f6ed82b3766a7164b7f4316659fab'
 for p,h in accepted['protectedModuleHashes'].items():assert sha((ROOT/p).read_bytes())==h
 parts=('CanonicalSort','CrossTrace','DeletionChain','LocalDiamond','RankObservation','RenamingComposition','WorkMeasure')
 texts={p:(ROOT/f'research/DGamma/CP5Confluence{p}Spike.idr').read_text() for p in parts}
 holes={p:re.findall(r'\?\w+',texts[p]) for p in parts}
 assert [len(holes[p]) for p in parts]==[1,2,0,0,0,1,0]
 assert {p:holes[p] for p in accepted['holes']}==accepted['holes']
 for name,st in accepted['holeStatements'].items():
  text=(ROOT/st['path']).read_text(); decl='0 '+name+' :'+text.split('0 '+name+' :',1)[1].split('\n\n',1)[0]
  assert decl==st['declarationVerbatim'] and sha(decl.encode())==st['declarationSHA256']
  assert decl.split('\n'+name,1)[0]==st['statementVerbatim']
 ld=texts['LocalDiamond'].encode(); i=ld.index(b'0 adjacentSwapSuffixSpike :')
 o19=('0 operationalAdjacentBlockSwapSpike :'+texts['CrossTrace'].split('0 operationalAdjacentBlockSwapSpike :',1)[1].split('\n\n',1)[0]).encode()
 marker='record ReplayedCanonicalEndpointBridge\n'
 bridge=(marker+texts['RenamingComposition'].split(marker,1)[1].split('\n\n||| Record-style compatibility eliminator',1)[0]).encode()
 slices={'adjacentSwapSuffixSpike':ld[i:i+1470],'O19Body':o19,'ReplayedCanonicalEndpointBridge':bridge,
         'LocalDiamond':ld,'DeletionChain':texts['DeletionChain'].encode()}
 region_hashes={k:dict(bytes=len(v),sha256=sha(v)) for k,v in slices.items()}
 assert region_hashes==accepted['regions']
 return dict(productionBase=PRODUCTION, cp3Blob=cp3, cp3StatementChecksSHA256=checks, protectedModuleHashes=accepted['protectedModuleHashes'],
             regions=region_hashes, census=[1,2,0,0,1], sevenCensus=[len(holes[p]) for p in parts], holes=holes)


def verify(archive=False):
 assert Path.cwd()==ROOT
 if archive:
  manifest=json.loads((ROOT/(PREFIX+'RAW-EVIDENCE-MANIFEST.json')).read_text())
  a=ROOT/manifest['archive'];assert sha(a.read_bytes())==manifest['archiveSHA256']
  with tarfile.open(a,'r:gz') as tf:
   members=tf.getmembers();assert all(m.isfile() and m.name.startswith('raw/') and '..' not in m.name for m in members)
   stored={m.name[4:]:tf.extractfile(m).read() for m in members}
   assert len(stored)==len(members) and set(stored)==set(manifest['files'])
  for name,info in manifest['files'].items(): assert sha(stored[name])==info['sha256'] and len(stored[name])==info['bytes']
  names=set(stored); get=lambda name:stored[name]
 else:
  names={p.name for p in RAW.iterdir() if p.is_file()}; get=lambda name:(RAW/name).read_bytes()
 load=lambda name:json.loads(get(name));   rows=lambda name:[json.loads(s) for s in get(name).decode().splitlines()]
 inventory=get('TARGETS.txt').decode().splitlines(); shift=load('shift.json')
 assert shift['restartFrontier']==git('rev-parse','a9e412b4').decode().strip()
 assert shift['oldRawUnavailable'] and shift['attemptsNotReset']
 historical=load('RESTART-RECONCILIATION.json'); assert historical['oldArchiveFound'] is False
 assert not git('log','--merges','--format=%H',BASE+'..HEAD').strip()
 records=rows('ledger.jsonl'); receipts=rows('commit-receipts.jsonl'); byid={r['unit']:r for r in records}
 assert len(records)==len(byid)
 requested={p.removesuffix('.request.json') for p in names if p.endswith('.request.json')}
 assert set(byid)==requested, 'each fresh shift request needs a receipt'
 groups={}; prior=shift['startUTC']
 for r in records:
  unit=r['unit'];req=load(unit+'.request.json'); frozen_inputs=load('HEAVY-TARGETS.json')
  assert req['unit']==unit and req['path']==r['path'] and prior<=req['timestampUTC']<=r['start']
  record_valid(r,get(unit+'.source'),get(unit+'.log').decode(),inventory)
  assert load(unit+'.json')==r and 'START '+unit in get(unit+'.wrapper.log').decode()
  assert r['declaredHeavy']==(r['path'] in frozen_inputs['declared48GiB'])
  prior=r['end']; assert r['start']<(shift['validationCutoff'] if unit.startswith('V') else shift['attemptCutoff'])
  if not unit.startswith('V'):
   group=unit.rsplit('-',1)[0];groups.setdefault(group,[]).append(r)
   assert group not in shift['forbiddenUnits'] and group!='X9prime' and group[0] in 'XNP'
   assert int(group[1:])<={'X':14,'N':14,'P':6}[group[0]]
   if group.startswith('X'):
    assert not re.search(r'^\s*import\s+[^\n]*(?:O19|O20|CrossTrace)',get(unit+'.source').decode(),re.M)
 assert set(groups)=={f'X{i}' for i in range(11,15)}|{f'N{i}' for i in range(1,15)}|{f'P{i}' for i in range(1,7)}
 for group,rs in groups.items():
  bounded_requests([int(r['unit'].rsplit('-',1)[1]) for r in rs],[],3)
  assert int(rs[-1]['passed'])==sum(r['passed'] for r in rs)
 assert not any(r['passed'] for r in groups['N2']); stop=load('N2-STOP.json')
 assert stop['attempts']==[r['unit'] for r in groups['N2']] and stop['event']=='FULL REVERT'
 assert b'externalLexAccessible' not in (ROOT/stop['path']).read_bytes()
 successful=[r for r in receipts if r['event']=='GUARDED COMMIT']
 assert {r['invocation'] for r in successful}=={r['unit'] for rs in groups.values() for r in rs if r['passed']}
 last_for_path={}
 for receipt in receipts:
  r=byid[receipt['invocation']];assert r['passed'] and r['sourceSHA256']==receipt['sourceHash']
  assert r['end']<=receipt['timestampUTC'] and not any(r['end']<x['start']<receipt['timestampUTC'] for x in records)
  commit=receipt['resultingCommitHash']
  changed=git('diff-tree','--no-commit-id','--name-only','-r',commit).decode().splitlines()
  assert set(changed)==set(receipt['paths'])
  if receipt['event']=='GUARDED COMMIT':
   assert receipt['paths']==[r['path']]; p=r['path']
   data=git('show',commit+':'+p);assert data==get(r['unit']+'.source') and sha(data)==receipt['sourceHashes'][p]
   previous=subprocess.run(['git','show',commit+'^:'+p],cwd=ROOT,capture_output=True)
   before=previous.stdout if previous.returncode==0 else b''
   assert len(decls(data)-decls(before))==1 and not decls(before)-decls(data)
   last_for_path[p]=data
  else:
   assert receipt['event']=='GUARDED ARTIFACT COMMIT'
   for p in receipt['paths']:
    assert p.startswith((PREFIX,'research-tests/run-l2r17-')) and not p.endswith('.idr')
    assert sha(git('show',commit+':'+p))==receipt['artifactHashes'][p]
 for p,data in last_for_path.items():assert (ROOT/p).read_bytes()==data
 expected_commits={r['resultingCommitHash'] for r in receipts}
 assert expected_commits <= set(git('rev-list','a9e412b4..HEAD').decode().splitlines())
 assert all(p.startswith((PREFIX,'research-tests/run-l2r17-')) for p in git('diff','--name-only',BASE,'HEAD').decode().splitlines())
 assert not git('diff',BASE,'--','src','dgamma.ipkg','NOTES.md','README.md','THM73-PLAN.md','research')
 assert not git('diff','--cached','--name-only').strip()
 seed=json.loads((ROOT/'research-tests/O6-L2R16-RESEED-MANIFEST.json').read_text())
 support=next(t for t in seed['ttcs'] if t['path']==SUPPORT)
 assert sha((ROOT/SUPPORT).read_bytes())==support['sha256'] and (ROOT/SUPPORT).stat().st_mtime_ns==support['mtimeNs']
 frozen=frozen_state()
 # Independently check all outside sources for a direct dependency into the
 # complete, newly checked module set. Absence implies no transitive dependent.
 plan=load('FINAL-VALIDATION-PLAN.json'); final=load('final-validation-result.json')
 target_data={t['path']:t for t in plan['targets']}; assert set(target_data)==set(inventory)
 native_modules={'DGamma.'+Path(p).stem for p in inventory}
 assert set(inventory)==set(git('diff','--name-only',BASE,'HEAD','--','*.idr').decode().splitlines())
 for p in git('ls-files','--','*.idr').decode().splitlines():
  text=(ROOT/p).read_text(); deps=set(re.findall(r'^\s*import\s+(?:public\s+)?([\w.]+)',text,re.M)) & native_modules
  assert not deps or p in target_data, 'missing external invalidation dependent: '+p
  if p in target_data:
   assert {Path(d).stem for d in target_data[p]['inClosureImports']}=={m.rsplit('.',1)[1] for m in deps}
   assert sha((ROOT/p).read_bytes())==target_data[p]['sourceSHA256']
 checked={t['path']:t for t in final['targets']}; assert set(checked)==set(target_data)
 for p,t in checked.items():
  if t['status']=='PASSED':
   r=byid[t['invocation']]; assert r['path']==p and r['passed'] and r['sourceSHA256']==target_data[p]['sourceSHA256']
   assert all(byid[checked[d]['invocation']]['end']<=r['start'] for d in target_data[p]['inClosureImports'])
  elif t.get('invocation') in byid: assert not byid[t['invocation']]['passed']
 pkg=final['seededPackage']
 if pkg['passed']:
  assert pkg==load('seeded-package.json') and prior<=pkg['start']<=pkg['end']
  assert pkg['command']==['idris2','--build',str(ROOT/'dgamma.ipkg')]
  assert not pkg['buildingLines'] and not re.search(r'^\d+/\d+: Building ',get('seeded-package.log').decode(),re.M)
  assert pkg['seedsVerified']==207 and pkg['seedsUnchanged'] and not pkg['freshTargetProofs']
  assert pkg['exit']==0 and pkg['maxSampleRSSKiB']<=pkg['rssLimitKiB'] and pkg['stopReason'] is None
  assert all(set(obs)=={'firstObservedUTC','lastObservedUTC'} for obs in pkg['overlaps'])
 assert final['passed']==(all(t['status']=='PASSED' for t in checked.values()) and pkg['passed'])
 assert sha(get('R207-CROSSTRACE-NEEDS.json'))=='e11612192fd38a5a15d7e9ee05acb5c084910cc790d0672d8d2e07ea08009f73'
 assert len(load('R207-CROSSTRACE-NEEDS.json')['statements'])==36
 processes=subprocess.check_output(['ps','-axo','pid,ppid,command'],text=True)
 assert not any('/idris2_app/idris2' in row and str(ROOT)+'/' in row and re.match(r'^\s*\d+\s+\d+\s+(?:\S*/)?(?:chez|scheme|chezscheme|idris2(?:\.so)?)(?:\s|$)',row) for row in processes.splitlines())
 return dict(passed=True, checkedHead=git('rev-parse','HEAD').decode().strip(), archiveVerified=archive,
  postRestartRecords=len(records),freshPasses=sum(r['passed'] for r in records),guardedSourceCommits=len(successful),
  closedValidation=final['passed'],targets=len(checked),seededPackage=pkg['passed'],frozen=frozen,
  noStagedFiles=True,ownCompilerRunning=False,supportSolutionSeedUntouched=True,
  humanMathematicalReview='External parent-owned reviewer required; this is compiler-free mechanical verification only.')


if __name__=='__main__':
 ap=argparse.ArgumentParser();ap.add_argument('--archive',action='store_true');ap.add_argument('--write-report',action='store_true');a=ap.parse_args()
 result=verify(a.archive)
 if a.write_report:(ROOT/(PREFIX+'INDEPENDENT-VERIFICATION.json')).write_text(json.dumps(result,indent=2)+'\n')
 print(json.dumps(result,indent=2))

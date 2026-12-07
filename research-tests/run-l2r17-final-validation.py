#!/usr/bin/env python3
"""Dependency-ordered L2R17 invalidation closure, then a seeded package check."""
import argparse
import datetime
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import time

ROOT = Path('/Users/vyacheslavshebanov/Work/dgamma-lane2')
OUT = Path('/tmp/dgamma-l2r17')
BASE = 'a9e789a9'
OWN = 'research-tests/O6-L2R17-Sources/DGamma/'


def utc():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def git(*args):
    return subprocess.check_output(['git', *args], cwd=ROOT)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def imports(source):
    return set(re.findall(r'^\s*import\s+(?:public\s+)?([\w.]+)', source, re.M))


def closure(dependencies, changed):
    selected = set(changed)
    while True:
        dependents = {p for p, needs in dependencies.items() if needs & selected}
        if dependents <= selected:
            break
        selected |= dependents
    ordered, added = [], set()
    while added != selected:
        ready = sorted(p for p in selected - added if (dependencies[p] & selected) <= added)
        assert ready, 'dependency cycle in selected closure'
        ordered.extend(ready)
        added.update(ready)
    return ordered


def validation_plan():
    paths = git('ls-files', '-z', '--', '*.idr').decode().rstrip('\0').split('\0')
    sources = {p: (ROOT / p).read_text() for p in paths}
    modules = {}
    for p, text in sources.items():
        match = re.search(r'^module\s+([\w.]+)', text, re.M)
        if match:
            modules.setdefault(match[1], set()).add(p)
    dependencies = {p: set().union(*(modules.get(m, set()) for m in imports(text))) for p, text in sources.items()}
    changed = set(git('diff', '--name-only', BASE, 'HEAD', '--', '*.idr').decode().splitlines())
    assert changed and changed <= set(sources)
    ordered = closure(dependencies, changed)
    inventory = {p for p in sources if p.startswith(OWN)}
    assert changed == inventory, 'unexpected old source edit or omitted L2R17 source'
    assert set(ordered) <= inventory, 'external dependent would require an explicit validation authorization'
    heavy = set(json.loads((OUT / 'HEAVY-TARGETS.json').read_text())['declared48GiB'])
    return dict(baseline=BASE, sourceHead=git('rev-parse', 'HEAD').decode().strip(), startPolicy='changed/new L2R17 sources from sealed L2R16 plus full reverse-import closure',
                inheritedClosurePolicy='194/200 inherited accepted; six R206 external blockers, not reclassified or in invalidation closure',
                sourceInventory=len(sources), targetCount=len(ordered), changedSources=sorted(changed),
                addedDependents=sorted(set(ordered) - changed),
                targets=[dict(path=p, sourceSHA256=sha((ROOT / p).read_bytes()), declaredGiB=48 if p in heavy else 18,
                              inClosureImports=sorted(dependencies[p] & set(ordered))) for p in ordered],
                package='guarded seeded dgamma.ipkg; zero Building required, not fresh source certification')


def write_json(path, data):
    temp = path.with_suffix(path.suffix + '.tmp')
    temp.write_text(json.dumps(data, indent=2) + '\n')
    temp.replace(path)


def run_final(plan):
    current = validation_plan()
    for key in ('targets', 'changedSources', 'addedDependents'):
        assert plan[key] == current[key]
    assert (OUT / 'source-closed.json').is_file()
    finish = json.loads((OUT / 'FINISH-TIMING-PLAN.json').read_text())
    state = {}
    for target in plan['targets']:
        p = target['path']
        assert sha((ROOT / p).read_bytes()) == target['sourceSHA256']
        bad = [q for q in target['inClosureImports'] if state[q]['status'] != 'PASSED']
        if bad:
            r = dict(path=p, status='BLOCKED by non-PASS closure import', blockedBy=bad)
        elif utc() >= (finish['longChecksStopUTC'] if target['declaredGiB'] == 48 else finish['allChecksStopUTC']):
            r = dict(path=p, status='UNCHECKED at cutoff')
        else:
            unit = 'V' + str(1700 + len(state))
            subprocess.run([sys.executable, '-I', str(ROOT / 'research-tests/run-l2r17-launch.py'), unit, p], cwd=ROOT, check=True)
            wrapper = OUT / (unit + '.wrapper.log')
            receipt = OUT / (unit + '.json')
            while not receipt.exists():
                if 'Traceback (most recent call last)' in wrapper.read_text():
                    break
                if utc() > finish['hardStopUTC']:
                    break
                time.sleep(.5)
            if not receipt.exists():
                r = dict(path=p, status='REJECTED without compiler receipt', invocation=unit, wrapperLog=wrapper.name)
            else:
                check = json.loads(receipt.read_text())
                assert check['path'] == p and check['sourceSHA256'] == target['sourceSHA256']
                r = dict(path=p, status='PASSED' if check['passed'] else 'REJECTED', invocation=unit,
                         sourceSHA256=check['sourceSHA256'], seconds=check['seconds'], buildingLines=check['buildingLines'],
                         declaredGiB=target['declaredGiB'], maxSampleRSSKiB=check['maxSampleRSSKiB'])
        state[p] = r
        print(json.dumps(r), flush=True)
        write_json(OUT / 'final-validation-progress.json', list(state.values()))
    package = OUT / 'seeded-package.json'
    if utc() < finish['allChecksStopUTC']:
        result = subprocess.run([sys.executable, '-I', str(ROOT / 'research-tests/run-l2r17-seeded-package.py')], cwd=ROOT)
        pkg = json.loads(package.read_text()) if package.exists() else dict(passed=False, exit=result.returncode, status='no package receipt')
    else:
        pkg = dict(passed=False, status='UNCHECKED at cutoff')
    passed = all(row['status'] == 'PASSED' for row in state.values()) and pkg['passed']
    final = dict(passed=passed, sourceHead=plan['sourceHead'], expected=len(plan['targets']), targets=list(state.values()),
                 seededPackage=pkg, completedUTC=utc())
    write_json(OUT / 'final-validation-result.json', final)
    return passed


def main():
    assert Path.cwd() == ROOT
    assert git('branch', '--show-current').decode().strip() == 'cp5-thm73-lane-a8a10'
    ap = argparse.ArgumentParser()
    ap.add_argument('--plan', action='store_true')
    args = ap.parse_args()
    plan_path = OUT / 'FINAL-VALIDATION-PLAN.json'
    if args.plan:
        assert not plan_path.exists()
        plan = validation_plan()
        write_json(plan_path, plan)
        (OUT / 'TARGETS.txt').write_text(''.join(f'{r["path"]}\n' for r in plan['targets']))
        write_json(OUT / 'source-closed.json', dict(sourceHead=plan['sourceHead'], timestampUTC=utc(), targetCount=plan['targetCount']))
        print(json.dumps(plan, indent=2))
    else:
        assert not (OUT / 'final-validation-result.json').exists()
        raise SystemExit(0 if run_final(json.loads(plan_path.read_text())) else 1)


if __name__ == '__main__':
    main()

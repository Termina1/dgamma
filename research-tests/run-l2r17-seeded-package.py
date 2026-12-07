#!/usr/bin/env python3
"""Seeded package acceptance only: zero Building, no source/cache changes.

This never re-elaborates a target by design. Refuse missing/stale seeds;
stop this process group if any native elaboration is observed. No locks.
"""
import datetime
import hashlib
import json
from pathlib import Path
import re
import signal
import subprocess
import time

ROOT = Path('/Users/vyacheslavshebanov/Work/dgamma-lane2')
OUT = Path('/tmp/dgamma-l2r17')


def utc():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def seed_inventory():
    package = ROOT / 'dgamma.ipkg'
    modules = re.findall(r'(?m)^\s*(?:modules =\s*)?(DGamma\.\w+),?\s*$', package.read_text())
    assert len(modules) == len(set(modules)) == 207, 'unexpected package inventory'
    records, issues = [], []
    for module in modules:
        part = Path(module.replace('.', '/'))
        source = ROOT / 'src' / part.with_suffix('.idr')
        ttc = ROOT / 'build/ttc/2025081600' / part.with_suffix('.ttc')
        if not source.is_file() or not ttc.is_file() or source.stat().st_mtime_ns > ttc.stat().st_mtime_ns:
            issues.append([module, 'missing/stale', source.is_file(), ttc.is_file()])
        else:
            records.append(dict(module=module, path=str(ttc.relative_to(ROOT)), source=str(source.relative_to(ROOT)),
                                sourceSHA256=digest(source), ttcSHA256=digest(ttc),
                                ttcMtimeNs=ttc.stat().st_mtime_ns, sourceMtimeNs=source.stat().st_mtime_ns))
    return dict(package='dgamma.ipkg', count=len(modules), records=records, issues=issues)


def owned_or_separate():
    for line in subprocess.check_output(['ps', '-axo', 'pid=,rss=,command='], text=True).splitlines():
        cells = line.strip().split(None, 2)
        if len(cells) != 3 or '/idris2_app/idris2' not in cells[2]:
            continue
        if Path(cells[2].split()[0]).name not in {'chez', 'scheme', 'chezscheme', 'idris2', 'idris2.so'}:
            continue
        yield int(cells[0]), int(cells[1]), str(ROOT) + '/' in cells[2]


def main():
    assert Path.cwd() == ROOT
    assert subprocess.check_output(['git', 'branch', '--show-current'], text=True).strip() == 'cp5-thm73-lane-a8a10'
    assert not subprocess.check_output(['git', 'diff', '452420c7', '--', 'src', 'dgamma.ipkg'])
    assert not subprocess.check_output(['git', 'diff', '--cached', '--name-only'])
    assert (OUT / 'source-closed.json').is_file(), 'source boundary first'
    assert not any(own for _, _, own in owned_or_separate()), 'own compiler already running'
    receipt = OUT / 'seeded-package.json'
    assert not receipt.exists(), 'one package request'
    start = utc()
    plan = json.loads((OUT / 'FINISH-TIMING-PLAN.json').read_text())
    before = seed_inventory()
    original = json.loads((OUT / 'START-PACKAGE-CACHE.json').read_text())
    historical = json.loads((ROOT / 'research-tests/O6-L2R16-RESEED-MANIFEST.json').read_text())
    support = next(x for x in historical['ttcs'] if x['path'].endswith('/CP4SupportSolution.ttc'))
    seeded_support = next(x for x in before['records'] if x['module'] == 'DGamma.CP4SupportSolution')
    if before['issues'] or before != original or (seeded_support['ttcSHA256'], seeded_support['ttcMtimeNs']) != (support['sha256'], support['mtimeNs']):
        receipt.write_text(json.dumps(dict(passed=False, startedCompiler=False, issues=before['issues'], reason='seed mismatch', start=start, end=utc()), indent=2) + '\n')
        raise SystemExit(1)
    assert utc() < plan['allChecksStopUTC'], 'finish reserve'
    command = ['idris2', '--build', str(ROOT / 'dgamma.ipkg')]
    log = OUT / 'seeded-package.log'
    overlaps = {}
    max_rss = 0
    rss_limit = 18 * 1024 * 1024
    stopped = None
    with log.open('w') as stream:
        compiler = subprocess.Popen(command, stdout=stream, stderr=subprocess.STDOUT, start_new_session=True)
        def stop(reason):
            nonlocal stopped
            if stopped is None:
                stopped = reason
                try:
                    import os
                    os.killpg(compiler.pid, signal.SIGTERM)
                except ProcessLookupError:
                    pass
        signal.signal(signal.SIGTERM, lambda sig, frame: stop('own wrapper interrupted'))
        signal.signal(signal.SIGINT, lambda sig, frame: stop('own wrapper interrupted'))
        stamps = {x['path']: x['ttcMtimeNs'] for x in before['records']}
        while compiler.poll() is None:
            t = utc()
            for pid, rss, own in owned_or_separate():
                if own:
                    max_rss = max(max_rss, rss)
                else:
                    overlaps.setdefault(pid, dict(firstObservedUTC=t, lastObservedUTC=t))['lastObservedUTC'] = t
            if re.search(r'^\d+/\d+: Building ', log.read_text(), re.M):
                stop('unexpected Building in seeded package')
            if any(not (ROOT / p).is_file() or (ROOT / p).stat().st_mtime_ns != mtime for p, mtime in stamps.items()):
                stop('forbidden TTC mutation during package check')
            if max_rss > rss_limit:
                stop('RSS guard')
            if t >= plan['allChecksStopUTC']:
                stop('finish cutoff')
            time.sleep(.25)
    transcript = log.read_text()
    lines = re.findall(r'^\d+/\d+: Building .+$', transcript, re.M)
    unchanged = before == seed_inventory()
    passed = compiler.returncode == 0 and not stopped and not lines and unchanged and 'Error:' not in transcript
    receipt.write_text(json.dumps(dict(passed=passed, startedCompiler=True, exit=compiler.returncode, start=start,
        end=utc(), command=command, buildingLines=lines, seedsVerified=before['count'], seedsUnchanged=unchanged,
        stopReason=stopped, rssLimitKiB=rss_limit, maxSampleRSSKiB=max_rss, overlaps=list(overlaps.values()),
        freshTargetProofs=0, transcript=transcript), indent=2) + '\n')
    raise SystemExit(0 if passed else 1)


if __name__ == '__main__':
    main()

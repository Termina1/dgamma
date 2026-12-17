# L2R67 — receipt index

Work-relative paths. `proof-index.json` indexes all 65 paid proof starts (42 guarded binds, 23 nonpasses). `source-blob-index.tsv` maps each bound source to exact parent, commit, blob, source/TTC hashes and receipt. `validation-index.json` pins all validation targets and all 207 package seeds. No credit on failed/interrupted starts; all 42 positive proof TTC hashes match D.

| Group | Targets | Jobs | Guard GiB | Own Building | Peak RSS (B) | Max live peaks (B) | Last end UTC |
|---|---:|---:|---:|---:|---:|---:|---|
| `d-package` | 1 | 1 | 18 | 0 | 252,329,984 | 252,329,984 | `2026-12-15T06:58:11.693434+00:00` |
| `d-01-heavy` | 7 | 1 | 48 | 7 | 4,083,236,864 | 4,083,236,864 | `2026-12-15T06:58:30.758462+00:00` |
| `d-02-heavy` | 7 | 1 | 48 | 7 | 5,879,169,024 | 5,879,169,024 | `2026-12-15T06:59:40.818133+00:00` |
| `d-03-heavy` | 7 | 1 | 48 | 7 | 5,708,070,912 | 5,708,070,912 | `2026-12-15T07:02:54.348925+00:00` |
| `d-04-heavy` | 7 | 1 | 48 | 7 | 5,596,528,640 | 5,596,528,640 | `2026-12-15T07:05:33.216001+00:00` |
| `d-05-heavy` | 7 | 1 | 48 | 7 | 6,322,995,200 | 6,322,995,200 | `2026-12-15T07:09:20.595505+00:00` |
| `d-06-heavy` | 7 | 1 | 48 | 7 | 6,688,063,488 | 6,688,063,488 | `2026-12-15T07:13:05.191607+00:00` |

## Exact evidence pins

- `dgamma-raw/l2r67/handoff.txt` — `709d5c73e00c767fb1d01e23abeafb0e091157102b7d3358b657375ce48d34b8`
- `dgamma-raw/l2r67/ASSEMBLY-FRONTIER.md` — `573a34149be6c74bde37596f450071564513669fec971a117c02cb353b887e7b`
- `dgamma-raw/l2r67/source-blob-index.tsv` — `4ef64e80f46a91fd2b55335ee360b73aeaebb111eb2672a9c933009aaa735543`
- `dgamma-raw/l2r67/proof-index.json` — `ea4dbb352d4a773d8e180b92e8d94742efc5f99ab00d26c05dd6501ad1983fbf`
- `dgamma-raw/l2r67/final-source-gate.log` — `0a2e9f466fba7e7501407ee194b9ca92b6c7258d3c12f39c9fc01785c8f22fb9`
- `dgamma-raw/l2r67/validation.plan.txt` — `95df1db456d126068f09d7048dffb18a6b367d94200e7e9d0d6020bcb72c5575`
- `dgamma-raw/l2r67/validation-batches.json` — `09d583ec62d8deb69832dc8e4536b73576642ad475cbcfc06ae3bb3c46798bed`
- `dgamma-raw/l2r67/validation-index.json` — `878a03c5443ec30a7cd213d61532bfa81694af0d76055879ff13425350f4bf62`
- `dgamma-raw/l2r67/evidence-summary.json` — `b4759fee6970c5aab366b6c7f90650ec38d0409ba7a22329e69a85ebdc879739`
- `dgamma-raw/l2r67/incremental.verify.log` — `48710fd89faa6b48fd85dc8c705a622f6defccac882607daf697608f5b1f3e2f`
- `dgamma-raw/l2r67/d-package/dgamma/receipt.json` — `fb3288ac1094d402aaf34ee83cc6f031fcca74b31b69be3a039dfe85da7390a0`

Each native has its own stdout/stderr, RSS samples, spawn and receipt. Batch `result.json` and sibling monitor stdout logs are retained. Heavy waits are represented by timestamps and monitor logs; the writer did not acquire locks or signal another lane.

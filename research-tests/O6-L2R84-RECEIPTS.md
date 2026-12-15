# L2R84 — receipt index

Work-relative paths. `proof-index.json` maps every proof start to the exact candidate, receipt, output, RSS trace and disposition/guarded commit. `source-blob-index.tsv` maps the 10 Git blobs to proof and validation pins. `validation-index.json` pins the affected closure and all 207 package source/TTC pairs. The pre-dispatch target/guard assignments were checked against the changed paths and exact closure; no CP4SupportSolution re-elaboration.

| Batch | Natives | Jobs cap | Guard GiB | Own Building | Peak RSS (B) | Monitor livePeakSum incl. terminal wait4 (B) | Last end UTC |
|---|---:|---:|---:|---:|---:|---:|---|
| `d-heavy` | 10 | 1 | 48 | 10 | 2,862,219,264 | 2,862,219,264 | `2026-12-15T20:32:38.608862+00:00` |
| `d-package` | 1 | 1 | 18 | 0 | 252,329,984 | 252,329,984 | `2026-12-15T20:32:55.486390+00:00` |

Proof natives serial, each declared 48 GiB with a 150 s native limit. A/B/C used 1/5/4 micros, 1/8/7 starts and 1/5/4 binds. First proof start `2026-12-15T20:21:18.003904+00:00`, last end `2026-12-15T20:31:35.971020+00:00`, peak 3,086,893,056 B. Four heavy admission wait lines across three proof monitors, none in validation. Proof/D PASS requires sole own `Building`, exit 0, no `Error` and fresh TTC. Proof + D + package = 27 native starts.

Nonpasses: `b01-1` ambiguous native/packet `passageRoot`; `b01-2` missing record namespace on qualification; `b02-1` missing direct import of `scanRootCatalog`; `c02-1` missing direct prefix import (exit 0 with `Error`); `c03-1` and `c03-2` missing direct `oldPacketTrail` and `appendAvailability` definitions while inferring the record indexes. The other five exited 1. All six diagnostics are retained and have guarded later passes in the same micros. No timeout, RSS stop, unexpected dependency rebuild, exhausted micro-unit, V or FULL.

## Exact evidence pins

- `dgamma-raw/l2r84/handoff.md` — `a7d8ddec4b45c3e492f70ac804add779aa39091e29a6995ba0112d66d32620cd`
- `dgamma-raw/l2r84/A-REPLAY-SEAM.md` — `4a22616006865a752c54ed9d21810797767b41ebaa09b68aef42f5615ee701fe`
- `dgamma-raw/l2r84/L2R83-REVIEW-READBACK.md` — `ea772a953fa80b8010a4cc58aea4340d9b0ef232d4cd5c19d22a20437617cd0e`
- `dgamma-raw/l2r84/O6-L2R84-AUDIT.md` — `08adac922f5adba0c642d0899cd231e64f99492da00c74b1f437ede7b395c18f`
- `dgamma-raw/l2r84/proof-index.json` — `0b985d596f551dc4aa044972e495369b1e15449c31196c55f98d6a52423b48e7`
- `dgamma-raw/l2r84/source-head.raw` — `2cbd606a0bacdd6390f171c2827cd051e2d90759d3e181f32d7eda72510687c6`
- `dgamma-raw/l2r84/source-ls-files.raw` — `aa7965d8ce052bbfd464c2f81ed8fee3971e203e8eeedee01b171e71c1cd2fa9`
- `dgamma-raw/l2r84/source-blob-index.tsv` — `6ebe25a1418b51c6763ecefb21c760e0fe9dede3aeea8d390698ace25c7bbf43`
- `dgamma-raw/l2r84/source-numstat.raw` — `bf268f2d2aab7d28af44a66d687d92f3938dfbd981672ee900a7f677a5713407`
- `dgamma-raw/l2r84/validation.plan.txt` — `781788140fa4d4608431472d7c1982c5f9c9f39d580534789356f5f46b34f7c4`
- `dgamma-raw/l2r84/validation-dispatch.json` — `a3453e7e127e24c2189a4ca525e75751147edc368a7a8d02615887c35deb2ed1`
- `dgamma-raw/l2r84/validation-index.json` — `fda0961a231d63161c739b8890075b18578318c3c3434cdaf2845ad39bdd40aa`
- `dgamma-raw/l2r84/evidence-summary.json` — `fb3120ad89c350d16cd77a397913a6c8d5a79e185fc0456dd6378ddbb8fa7c58`
- `dgamma-raw/l2r84/final-source-gate.log` — `790716f68f280edb09c060ce67ab27d7e455d36e546d3fbe142e869b5c97f260`
- `dgamma-raw/l2r84/post-validation-gate.log` — `8bfa0b370681d2b31f680cc6a343475f1e0b8af152656e1e6fadcf81a390c99b`
- `dgamma-raw/l2r84/incremental.verify.log` — `b54a60a92047ddced74926445eb78f57293a4a941e0a167d240df592d7db2230`
- `dgamma-raw/l2r84/current-proof-pins.verify.log` — `e40ce2078346cc523f4280443b1113a5a3fa76d32c24c25cbcbd4d4c3aac9794`
- `dgamma-raw/l2r84/d-package/dgamma/receipt.json` — `7edad89aed46bc8f292c18e3621f58eea7988405bceb79340084a4e2d5a3910c`
- `dgamma-raw/l2r84/d-package/result.json` — `57bfc81759124b5b32a208205460dd75446fd0bc45dcd5ee75dbea59d89f4a8d`
- `dgamma-raw/l2r84/d-heavy/result.json` — `7604f6c4fb65cbea68fbda585f2d7d9834b313cb9415a7ffd74a12f128a63726`
- `dgamma-raw/l2r84/d-package.monitor.log` — `0963336efd544d88b6fd2833b6dcf01f41f9dd0efd376ca0c0d1921502f6cf4a`
- `dgamma-raw/l2r84/d-heavy.monitor.log` — `af686e91f451638c25ffb0d9dae19a0b5a75ca09ae527b486b6ad8e2ef0b3c50`

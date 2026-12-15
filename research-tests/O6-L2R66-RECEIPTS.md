# L2R66 — receipt index

Work-relative paths. `proof-index.json` enumerates 88 paid proof starts (69 binds, 19 uncredited rejects). `source-blob-index.tsv` maps each bound file to its exact Git parent/commit, source SHA and receipt. `validation-index.json` pins all validation/start/exit/output/TTC data and all 207 package seeds. All 69 final target TTC hashes equal the successful proof TTC hashes.

| Group | Targets | Jobs | Guard GiB | Own Building | Peak RSS (B) | Max live peaks (B) | Last end UTC |
|---|---:|---:|---:|---:|---:|---:|---|
| `d-package` | 1 | 1 | 18 | 0 | 252,329,984 | 252,329,984 | `2026-12-15T05:02:34.875569+00:00` |
| `d01-light` | 18 | 4 | 18 | 18 | 312,590,336 | 815,398,912 | `2026-12-15T05:02:37.914422+00:00` |
| `d02-heavy` | 1 | 1 | 48 | 1 | 277,053,440 | 277,053,440 | `2026-12-15T05:02:38.612047+00:00` |
| `d03-light` | 1 | 4 | 18 | 1 | 253,460,480 | 253,460,480 | `2026-12-15T05:02:39.267165+00:00` |
| `d04-heavy` | 5 | 1 | 48 | 5 | 313,409,536 | 313,409,536 | `2026-12-15T05:02:42.005897+00:00` |
| `d05-light` | 1 | 4 | 18 | 1 | 314,114,048 | 314,114,048 | `2026-12-15T05:02:42.794724+00:00` |
| `d06-heavy` | 1 | 1 | 48 | 1 | 343,343,104 | 343,343,104 | `2026-12-15T05:02:43.649926+00:00` |
| `d07-light` | 1 | 4 | 18 | 1 | 4,034,871,296 | 4,034,871,296 | `2026-12-15T05:02:45.077676+00:00` |
| `d08-heavy` | 6 | 1 | 48 | 6 | 4,109,516,800 | 4,109,516,800 | `2026-12-15T05:03:02.496729+00:00` |
| `d09-heavy` | 6 | 1 | 48 | 6 | 4,096,524,288 | 4,096,524,288 | `2026-12-15T05:03:29.593257+00:00` |
| `d10-heavy` | 6 | 1 | 48 | 6 | 2,158,673,920 | 2,158,673,920 | `2026-12-15T05:04:23.584558+00:00` |
| `d11-heavy` | 6 | 1 | 48 | 6 | 5,577,277,440 | 5,577,277,440 | `2026-12-15T05:07:23.854290+00:00` |
| `d12-heavy` | 6 | 1 | 48 | 6 | 5,821,726,720 | 5,821,726,720 | `2026-12-15T05:12:03.191962+00:00` |
| `d13-heavy` | 6 | 1 | 48 | 6 | 6,588,727,296 | 6,588,727,296 | `2026-12-15T05:14:56.947989+00:00` |
| `d14-heavy` | 5 | 1 | 48 | 5 | 6,083,870,720 | 6,083,870,720 | `2026-12-15T05:17:21.233411+00:00` |

## Exact evidence pins

- `dgamma-raw/l2r66/entry.txt` — `b31eae6dd19722033455bf66a3e67b555a5be34391bc027bb28f4230b7644fab`
- `dgamma-raw/l2r66/L2R65-P2.md` — `7593918e41a675bc4a1ae48588f76c2c302086044048b4767a80a70d22072b41`
- `dgamma-raw/l2r66/A02-STOP.md` — `05b6b0d415725e194f70d7bcad5623801f20949b7a2cee5443f6bdabe765f1c4`
- `dgamma-raw/l2r66/C26-RULING.md` — `1fcc1dc9694fe0dd561713e23e65cfdac68bfbc93b11beaf3011dbabb2d69c1a`
- `dgamma-raw/l2r66/source-blob-index.tsv` — `bf60a473e9e1d5324036972088a2f422a7654f587c3d3e1b786cfdab59facb2c`
- `dgamma-raw/l2r66/proof-index.json` — `0980636cf3aa197a65f6138483c7471e6de51c0e04208f8edc8ae3ae1bf72c09`
- `dgamma-raw/l2r66/final-source-gate.log` — `fc3ef4bcf5573c8e468b28f9d7a9a01300b1c9a63f467ea15ef29d381d959e1e`
- `dgamma-raw/l2r66/validation.plan.txt` — `5fba816afcac8b4f57b2b3dbd7e7e6089cce6858e5e1227d680f7dba32c52058`
- `dgamma-raw/l2r66/validation-batches.json` — `5f69ba0ff5502243395ea342281754c981176786b1aa900239f1842d63e58181`
- `dgamma-raw/l2r66/validation-index.json` — `e57664f210064bad49a7d0010f4adcbca09b3220834dd6940e0f94332aac501d`
- `dgamma-raw/l2r66/evidence-summary.json` — `7da3a831a6656e637518f5c9017e963ecba72238309487cd4b4bf1eec3c54c08`
- `dgamma-raw/l2r66/incremental.verify.log` — `4ec480bacaabbf3435dca9182cc31eaa76af5a775ca298617033f5f368f95c58`
- `dgamma-raw/l2r66/d-package/dgamma/receipt.json` — `fc3c481bf5898049e05c49d051b440cd468bd0f01de317b243771c7960ded15f`

Per-batch `result.json` and sibling `.monitor.log` are retained in that raw group. Cross-lane overlap is represented only by monitor/receipt observations; no cross-lane signalling or lock activity.

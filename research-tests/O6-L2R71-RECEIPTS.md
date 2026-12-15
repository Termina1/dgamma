# L2R71 — receipt index

Work-relative paths. `proof-index.json` indexes 46 authentic starts, 27 guarded binds and 19 nonpasses. `source-blob-index.tsv` maps each bound source to exact parent, commit, blob, source/TTC hashes and receipt. `validation-index.json` pins all validation targets and all 207 package seeds. No credit for failures. All 27 proof TTCs match D.

| Batch | Natives | Jobs | Guard GiB | Own Building | Peak RSS (B) | Max sampled live peaks (B) | Last end UTC |
|---|---:|---:|---:|---:|---:|---:|---|
| `d-package` | 1 | 1 | 18 | 0 | 252,362,752 | 252,362,752 | `2026-12-15T11:58:58.282369+00:00` |
| `d-01-light` | 1 | 4 | 18 | 1 | 230,932,480 | 230,932,480 | `2026-12-15T11:58:59.146803+00:00` |
| `d-02-heavy` | 1 | 1 | 48 | 1 | 241,795,072 | 241,795,072 | `2026-12-15T11:58:59.884801+00:00` |
| `d-03-light` | 3 | 4 | 18 | 3 | 297,697,280 | 297,697,280 | `2026-12-15T11:59:00.623446+00:00` |
| `d-04-heavy` | 1 | 1 | 48 | 1 | 320,602,112 | 320,602,112 | `2026-12-15T11:59:01.467759+00:00` |
| `d-05-light` | 4 | 4 | 18 | 4 | 284,229,632 | 284,229,632 | `2026-12-15T11:59:02.786966+00:00` |
| `d-06-heavy` | 1 | 1 | 48 | 1 | 279,183,360 | 279,183,360 | `2026-12-15T11:59:03.634715+00:00` |
| `d-07-light` | 1 | 4 | 18 | 1 | 307,904,512 | 307,904,512 | `2026-12-15T11:59:04.453113+00:00` |
| `d-08-heavy` | 7 | 1 | 48 | 7 | 318,570,496 | 318,570,496 | `2026-12-15T11:59:09.794828+00:00` |
| `d-09-heavy` | 5 | 1 | 48 | 5 | 349,913,088 | 349,913,088 | `2026-12-15T11:59:13.807418+00:00` |
| `d-10-light` | 1 | 4 | 18 | 1 | 1,425,637,376 | 1,425,637,376 | `2026-12-15T11:59:15.017463+00:00` |
| `d-11-heavy` | 2 | 1 | 48 | 2 | 1,658,142,720 | 1,658,142,720 | `2026-12-15T11:59:21.010945+00:00` |

## Exact evidence pins

- `dgamma-raw/l2r71/start.md` — `390afa0e476837bd325a4469396db2f1789429c338446492df891820c9d0b6f4`
- `dgamma-raw/l2r71/proof-index.json` — `632275ce60a00b98f7b42c205e45708cc444ccaba8078fa67539f41c0389272d`
- `dgamma-raw/l2r71/source-blob-index.tsv` — `ef67a64f28bdc59019aca8000246dbf159e00361d054756b93d3e77375ecae50`
- `dgamma-raw/l2r71/final-source-gate.log` — `28b93566137eb4d8a43ae170dbc9f131f24759cedfe3d137ea63e3a694046ce1`
- `dgamma-raw/l2r71/validation.plan.txt` — `3a5964c23206182ba78c5be39350a5f30f89deac59eb2f0d21eeaaece86f8805`
- `dgamma-raw/l2r71/validation-batches.json` — `5dd9c89b5ee74f232fb8cac7bed7f0d828a789e74912c48675f5e0743007b18e`
- `dgamma-raw/l2r71/validation-index.json` — `fdbfdb3f4971e9b3ee5204a6dbedb7ef2b6ce5be9f040338450912ac43eea0d4`
- `dgamma-raw/l2r71/evidence-summary.json` — `9e61df9e57eb7c4bc55d615e1eb6dba461b39c62a89652861714e137c9090dea`
- `dgamma-raw/l2r71/incremental.verify.log` — `e3f6735d47bd2d5d8cb9de6a668397580cd7459374ffd5b2cb9ccf196bf65511`
- `dgamma-raw/l2r71/d-package/dgamma/receipt.json` — `31baf7e5db54eed6b09801994918ef1105daaf60868aabc63bcdbe9f6d966d0f`
- `dgamma-raw/l2r71/B05-STOP.md` — `67c4e48307619e4605f3c70d0fa6a6acc68cf16eb5e6a000b793fd9ca6afa5c2`
- `dgamma-raw/l2r71/B05-final-reverted.idr` — `439516a075a8a46b66243ed92db26b83a314a7ceca7b60fe85f45b1e6c91142c`
- `dgamma-raw/l2r71/C10-STOP.md` — `2561a9710ec05c70338c593589e875eddd910230db403a8be353583daacf5ee2`
- `dgamma-raw/l2r71/C10-final-reverted.idr` — `d3ef8921c3e9c270d0977a2502fd0c643d1a109883577e88b3be1789ae19fb64`
- `dgamma-raw/l2r71/C11-STOP.md` — `be7bcbf5127efa1b5bbe7d802b260699ef1ce61329aa96da8fb37b6ab9d7b9e4`
- `dgamma-raw/l2r71/C11-final-reverted.idr` — `b357a66c0fc173d5e9257f0f5146a80e7f632d47230f00c9320599ad25e3cbe6`

The 19 proof nonpasses are diagnostic only. `jobs` is a limit, not a claim that all configured slots overlapped. All starts/ends are in the raw indexes; heavy-monitor waits remain in the corresponding `.monitor.log` files. No native dependency `Building`, uncredited cache refresh, or outstanding owned monitor.

# L2R79 — receipt index

Work-relative paths. `proof-index.json` maps all real starts to their exact receipts, candidate bytes by SHA, raw output/RSS hashes and guarded commits (successes only). `source-blob-index.tsv` maps the 45 Git blobs to proof and validation pins. `validation-index.json` pins the exact closure; the seeded package receipt pins all 207 package sources/TTCs.

| Batch | Natives | Jobs cap | Guard GiB | Own Building | Peak RSS (B) | Max sampled live peaks (B) | Last end UTC |
|---|---:|---:|---:|---:|---:|---:|---|
| `d-01-heavy` | 45 | 1 | 48 | 45 | 2,496,954,368 | 2,496,954,368 | `2026-12-15T17:14:27.252161+00:00` |
| `d-package` | 1 | 1 | 18 | 0 | 252,329,984 | 252,329,984 | `2026-12-15T17:12:20.529550+00:00` |

Proof natives serial, guard 48 GiB and per-native 150 s cap. Units A/B/C used 18/14/14 micros, 22/18/14 starts and 17/14/14 binds. Peak proof RSS 2,505,932,800 B; first start `2026-12-15T16:44:20.618571+00:00`, last end `2026-12-15T17:11:54.062513+00:00`. Credited natives: sole own Building (quiet package separate), exit 0, no Error, fresh TTC. Two exit-0 Error rejects: `a18-2`, `a18-3`; seven exit-1 diagnostics: `a03-1`, `a10-1`, `a18-1`, `b02-1`, `b09-1`, `b10-1`, `b12-1`. No V, FULL or unchanged dependency rebuild. Package + proof + D = 100 native starts. Ten proof monitors waited for an older declared-heavy monitor, not overlapping heavy natives. At the post-validation gate the only candidate was in main, not this lane.

## Exact evidence pins

- `dgamma-raw/l2r79/start.md` — `279967880569a56b7c25cddab17f1a4106144760c2754cec05335d28d19c42bb`
- `dgamma-raw/l2r79/A18-STOP.md` — `1df1d2a667464d254160b201bfed11c501655a77d42aba68f1e7851b89f7be79`
- `dgamma-raw/l2r79/O6-L2R79-AUDIT.md` — `05abe33a631171d51777969b948c96d240dc8b463232167e66b3847cbe5707a8`
- `dgamma-raw/l2r79/proof-index.json` — `e0725facfc7858f54880f25e431c5dfe1b3e8328f76f05d51b97693857e60e11`
- `dgamma-raw/l2r79/source-blob-index.tsv` — `da2082300e3c805ade786092cc6dde07df1e6577e4999188f5af199ef466d0f8`
- `dgamma-raw/l2r79/validation.plan.txt` — `935f01661e19e43284efe8f13d2efb2877d0936f600768d567d5320efd78d303`
- `dgamma-raw/l2r79/validation-index.json` — `aef59804de3b7f38167d7464857fe7315f99229692cdfd6efcc3317b9edb0613`
- `dgamma-raw/l2r79/evidence-summary.json` — `20d8eff2772e6d4a9087f003242ca3997940fef8494e44c325d2726aa05b0af3`
- `dgamma-raw/l2r79/final-source-gate.log` — `efa7222b2138bcb0347a48101681d98c9ca57ff5303e8bc9013bca83d9f0d19c`
- `dgamma-raw/l2r79/post-validation-gate.log` — `854cb7aaf9c995c7f7bf1cae5610cc237c6c2a54ee7416d4ee2fa904704071d5`
- `dgamma-raw/l2r79/incremental.verify.log` — `f30f9078e5f58c3ba3566a99574114eefe97726b421869847644a3262dab35c8`
- `dgamma-raw/l2r79/current-proof-pins.verify.log` — `9f52e4ff34d18a91fa1011fa09ffda3dc853eefaaa6710799f4e5086f605e080`
- `dgamma-raw/l2r79/d-package/dgamma/receipt.json` — `34c1a285afe6052ec9e4cc5c20ae075130276edbd3e947b13c9aa88dffb459d6`
- `dgamma-raw/l2r79/d-01-heavy/result.json` — `ac03a8a9958656113e5ba93aac5ce18c26d5f0fe2a188439296a657446498ae7`
- `dgamma-raw/l2r79/d-package.monitor.log` — `9a39635a820964aec132cff5f16d2a63bb741ca79f52782ed9d1adc620e69b8a`
- `dgamma-raw/l2r79/d-01-heavy.monitor.log` — `6cdd4910980b62aa90fd513a73cdc0d45b7d49dc6f9abc3f2c9d0b6e7b9f40d0`

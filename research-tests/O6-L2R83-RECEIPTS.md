# L2R83 — receipt index

Work-relative paths. `proof-index.json` maps all proof starts to their actual receipts, candidates, logs, RSS, dispositions and guarded commits. `source-blob-index.tsv` maps the 19 Git blobs to proof and validation pins. `validation-index.json` pins the affected closure and all 207 package source/TTC pairs.

| Batch | Natives | Jobs cap | Guard GiB | Own Building | Peak RSS (B) | Monitor livePeakSum (includes terminal wait4) (B) | Last end UTC |
|---|---:|---:|---:|---:|---:|---:|---|
| `d-package` | 1 | 1 | 18 | 0 | 252,329,984 | 252,329,984 | `2026-12-15T20:04:17.576900+00:00` |
| `d-light` | 2 | 4 | 18 | 2 | 243,384,320 | 243,384,320 | `2026-12-15T20:04:28.319397+00:00` |
| `d-heavy` | 17 | 1 | 48 | 17 | 1,966,358,528 | 1,966,358,528 | `2026-12-15T20:05:55.432328+00:00` |

Proof natives serial: 2 at 18 GiB/60s and 20 at 48 GiB/150s. A/B/C used 4/4/11 micros, 4/4/14 starts and 4/4/11 binds. First proof start `2026-12-15T19:47:17.369362+00:00`, last end `2026-12-15T20:03:09.861151+00:00`, peak 1,819,148,288 B. Heavy admission waits: four events across four proof monitors, none in validation. Proof/D PASS requires sole own `Building`, exit 0, no `Error` and fresh TTC. The separate package is quiet. Proof + D + package = 42 native starts.

Nonpasses: `c02-1` and `c02-2` exited 0 with `Error` for missing direct imports `nativeRequests` and `assembledTrace`; `c06-1` exited 1 on reserved binder `prefix`. All are retained and have guarded later passes in the same micros. No exhaustion, timeout, RSS stop, unexpected dependency rebuild, V or FULL. Administrative non-native errors are recorded separately.

## Exact evidence pins

- `dgamma-raw/l2r83/PRIOR.md` — `ab4f71f22fcaa5215f408d2bef27404d370a7e76b12ead9b86ca4df758fef2df`
- `dgamma-raw/l2r83/administrative-notes.md` — `f5c0265ddf276b55a2b978358ce67bbb0e39fedee382c11a728fba5bac030361`
- `dgamma-raw/l2r83/NEXT-LEAD.md` — `d3d635ac20804ff97e399a4d3bf84a75c63f4188c30912460008dbeb77d4d83e`
- `dgamma-raw/l2r83/O6-L2R83-AUDIT.md` — `552a7db57cf369f8db86d30ee70d4e90c646c4dbe60d6954efe93a8c4066f563`
- `dgamma-raw/l2r83/proof-index.json` — `08fe5906708f133948bc07e858a0f46f77b1a177921f7317dd9d095700140398`
- `dgamma-raw/l2r83/source-bind-git.raw` — `1ec612998d9da8a49db7fd8803e2f2bd24dc5e190390f43cdd5bfdac01bbbc4d`
- `dgamma-raw/l2r83/source-ls-files.raw` — `87ff6f9a6bc1470ff41316017aca3067a67f25870afefea5154d88217501155f`
- `dgamma-raw/l2r83/source-blob-index.tsv` — `1b50efa03476d5bf8b04c987c87b3cdb4f3de82f9b73b33ecfb80a840f838581`
- `dgamma-raw/l2r83/source-numstat.raw` — `386a6e29ff3d6c46e248949b2cd6463ce6d32f04089018e6a1cc0b56101a0d92`
- `dgamma-raw/l2r83/validation.plan.txt` — `aa3f4fb406e5712d6f9bb7593e77771fd91896e554ed9a0d7c9b92129b7f47e4`
- `dgamma-raw/l2r83/validation-light.plan.txt` — `9c931a62e3510cb46e4ed5e46788e6e80cf9a3b52d508bd521fe17769788e26c`
- `dgamma-raw/l2r83/validation-heavy.plan.txt` — `edbf589fd52ac13bcda34155ffb8b8931181f5bfff4987864f369f78341a605f`
- `dgamma-raw/l2r83/validation-index.json` — `6d7f90f0d85073793310c63ea154f0671a163e3755f4eff6619c7e541edbf7d9`
- `dgamma-raw/l2r83/evidence-summary.json` — `776f059d80b349d10c2073b681b2a41161c42c7bb6d7202bfee4f39a64041572`
- `dgamma-raw/l2r83/final-source-gate.log` — `dd61a68806a16c9e15f0a41323bd3bc66aa0593e9297a260cb196cfba4255b55`
- `dgamma-raw/l2r83/post-validation-gate.log` — `0191460d8bf9dd289a063b88dbcd31628e4b3aef39007754504eb6ef3bcc1835`
- `dgamma-raw/l2r83/incremental.verify.log` — `a702c97d04563e121b1d16ec02aa781ab061aa50d7423eb88e88b174e1499956`
- `dgamma-raw/l2r83/current-proof-pins.verify.log` — `8fed697f57b974b0eecab77ba26b955ffcd1a1d5acdd405a18252fca3557c0a6`
- `dgamma-raw/l2r83/d-package/dgamma/receipt.json` — `d71bd3634d73485d1d1fc3955c39c6961985b23887eafe133ccb28576d3dac8e`
- `dgamma-raw/l2r83/d-package/result.json` — `e40da6ac15c0ca0c2c4b21c36c9d269d50c7aed40c98a4def84398bd55154a77`
- `dgamma-raw/l2r83/d-light/result.json` — `e294c0311b0476524a79ace613c6431655a15c378979238c73c30741499d9365`
- `dgamma-raw/l2r83/d-heavy/result.json` — `0a77366bea9a3010ab314b1c91742ee75a4808a7b890d9cbc5725702f5d9ce84`
- `dgamma-raw/l2r83/d-package.monitor.log` — `f67ddce6eafd64f246097f62cd41ddb65c7f01fcdbea680f98a7f4efb0c858b2`
- `dgamma-raw/l2r83/d-light.monitor.log` — `f76d2fc5dfea8e1d1b947273a6ed8e418f0f90b25a43c24785467984019f8fdb`
- `dgamma-raw/l2r83/d-heavy.monitor.log` — `7a6bef3dac1b6d65203d15b5093814cf5cd31f0702e5398e11b6e3760a9a9c5b`

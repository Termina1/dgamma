# L2R82 — receipt index

Work-relative paths. `proof-index.json` maps every actual proof start to receipt, candidate, raw stdout/stderr, RSS samples and disposition, including the guarded commit for each pass. `source-blob-index.tsv` maps the 39 checked Git blobs to proof and validation pins. `validation-index.json` pins the affected closure and all 207 package source/TTC pairs.

| Batch | Natives | Jobs cap | Guard GiB | Own Building | Peak RSS (B) | Monitor livePeakSum (includes terminal wait4) (B) | Last end UTC |
|---|---:|---:|---:|---:|---:|---:|---|
| `d-package` | 1 | 1 | 18 | 0 | 252,329,984 | 252,329,984 | `2026-12-15T19:39:36.716355+00:00` |
| `d-light` | 6 | 4 | 18 | 6 | 1,431,322,624 | 1,431,322,624 | `2026-12-15T19:39:50.795339+00:00` |
| `d-heavy` | 33 | 1 | 48 | 33 | 2,093,318,144 | 2,093,318,144 | `2026-12-15T19:40:42.028519+00:00` |

Proof natives serial: 7 under 18 GiB/60s and 39 under 48 GiB/150s. A/B/C used 10/10/19 micros, 12/12/22 starts and 10/10/19 binds. Proof first start `2026-12-15T18:57:48.253268+00:00`, last end `2026-12-15T19:38:56.523198+00:00`, peak 2,132,148,224 B. Heavy admission waits: 18 wait events in 13 proof monitors and none in validation. All credited proof/D checks had sole own `Building`, exit 0, no Error and fresh TTC. The package was separately quiet. Proof + D + package = 86 native starts.

Nonpasses (exit 1): `a08-1` missing list identity lemma, `a10-1` successor-addition orientation, `b09-1` missing direct fixture import, `b09-2` dependent impossible pattern, `c04-1` missing direct `justInjective`, `c13-1` accumulator-based `any`, `c15-1` missing direct `lteToLeTrue`. Each has a later guarded pass in the same micro. No new exhausted seams, V, FULL or unchanged dependency rebuild. Two administrative nonstarts are distinguished in `administrative-notes.md`.

## Exact evidence pins

- `dgamma-raw/l2r82/START.md` — `ac9ff6b6b50d72ee8db0e5176f528b68be5797cbb00569639b3814a57d39ad57`
- `dgamma-raw/l2r82/prior-review-p2.md` — `95bcef9db5075077218eabe004f74d2eb35ccb610e17d4bdbc31d7bd3caa09ad`
- `dgamma-raw/l2r82/administrative-notes.md` — `f33f92833d15d1587212cf5230d3b6e207864f310b0168475e677cb5e4cea71b`
- `dgamma-raw/l2r82/proof-scope.md` — `648733be9566e2ce73e731b81859ac8244948c33ff6c4268f65a509488d3c912`
- `dgamma-raw/l2r82/O6-L2R82-AUDIT.md` — `10e4d0547bbd41f8ff5f739a225afd4abd6cfa07140dd29a2575ea7423149dba`
- `dgamma-raw/l2r82/proof-index.json` — `69188ef602ea3009bd432b90cf01cc71ed120987ab2363ab561bbaf29284662f`
- `dgamma-raw/l2r82/source-bind-git.raw` — `2a02e6a8594842304b7ef5013a76464f1e36fda9c38634d557f464b94f9838b7`
- `dgamma-raw/l2r82/source-blob-index.tsv` — `503cb611dfd6bf9c8d01535f6b913c98ef30f04d113b015faccc7bb76d5f36f5`
- `dgamma-raw/l2r82/source-numstat.raw` — `79229ab006a24b6ed293dcfecbbed8c050d0fdcd6ff15a3b69210b03e49fb4a7`
- `dgamma-raw/l2r82/validation.plan.txt` — `fc2b8e246931165bd8ac11d2bbb873c9e5242433653c99d9ac0b7393ddd42700`
- `dgamma-raw/l2r82/validation-light.plan.txt` — `55e3597ff262e53740272b6034a9d419d257f83c0cfb06a5e350ffc0b5168cbb`
- `dgamma-raw/l2r82/validation-heavy.plan.txt` — `e20853576f3fc35756cbe126245bd8edd5af4e5aef6a31518fb210bfabf3a097`
- `dgamma-raw/l2r82/validation-index.json` — `252f0b6adf8216bedf5d1aa36594cd01744cb13bbbc1e9911cd0df98377feb09`
- `dgamma-raw/l2r82/evidence-summary.json` — `012eddaf6fae99f05c95e3ae7b7cc40217f5edd7c2c10c3109bf7b1fd174e50c`
- `dgamma-raw/l2r82/final-source-gate.log` — `fd99b150b7648e33efc8816e96027c0d9890bb4311e8c03d8a4ab2b089c74f44`
- `dgamma-raw/l2r82/post-validation-gate.log` — `06838209fe7e1e45788a6b828b01ff86a94a150e2fc9f8f4e622b2d06005e9c1`
- `dgamma-raw/l2r82/incremental.verify.log` — `db5b29bb6d8fa6d2301b399a53c6d59e410f6bb5935769c1b63146eb9a5727cd`
- `dgamma-raw/l2r82/current-proof-pins.verify.log` — `c84dc882d120672eaaedd84e031647dbdc8bc192cf438382fc6687c68f3fc188`
- `dgamma-raw/l2r82/d-package/dgamma/receipt.json` — `aa1896813e6ff514a9b669eff7e684504eb4b66c57bfc9528a1381299cac044e`
- `dgamma-raw/l2r82/d-package/result.json` — `d22d0359fbf0aa58bdbc0ad2e7856930358920f1a1edc8804711da5b74919189`
- `dgamma-raw/l2r82/d-light/result.json` — `322ac2ae95f93d26a3c3692967247fd6032052340b47e5fc0e4670ea0af654b0`
- `dgamma-raw/l2r82/d-heavy/result.json` — `13ea20eaf2b5f897562f89c8b29d1113200bf2762334fa6a59e13785ffdc5032`
- `dgamma-raw/l2r82/d-package.monitor.log` — `0e5132e506848c6c7fbcf6049d0df165aa303ab53b403a6e5499f15b46320ddc`
- `dgamma-raw/l2r82/d-light.monitor.log` — `3b86e8e3e99b3197375eb79a99475727d6789e847a02a144ae49eaeb000ef1dd`
- `dgamma-raw/l2r82/d-heavy.monitor.log` — `11e292d369ac65d362cf6490ed7857488b43f625991445bd8d67381272546d2f`

# L2R85 — receipt index

Work-relative paths. `proof-index.json` maps every proof start to its exact candidate, receipt, output, RSS trace and disposition/guarded commit. `source-blob-index.tsv` maps the 21 new Git blobs to proof and validation pins. `validation-index.json` pins the affected closure and all 207 package source/TTC pairs. The pre-dispatch target/guard assignments were checked against the exact affected closure; no CP4SupportSolution re-elaboration.

| Batch | Natives | Jobs cap | Guard GiB | Own Building | Peak RSS (B) | Monitor livePeakSum incl. terminal wait4 (B) | Last end UTC |
|---|---:|---:|---:|---:|---:|---:|---|
| `d-heavy` | 21 | 1 | 48 | 21 | 1,419,608,064 | 1,419,608,064 | `2026-12-15T21:08:12.939802+00:00` |
| `d-package` | 1 | 1 | 18 | 0 | 252,329,984 | 252,329,984 | `2026-12-15T21:08:39.397498+00:00` |

Proof natives serial, each declared 48 GiB with a 150 s native limit. A/B/C used 7/7/8 micros, 8/10/16 starts and 7/7/7 binds. First proof start `2026-12-15T20:39:55.372247+00:00`, last end `2026-12-15T21:07:33.627718+00:00`, peak 1,402,241,024 B. Proof + D + package = 56 native starts. Six heavy admission wait lines across five proof monitors; no overlapping declared-heavy natives admitted in this lane. Proof/D PASS requires sole own `Building`, exit 0, no `Error` and fresh TTC.

13 retained nonpasses: a07-1, b06-1, c08-1/2 are exit 0 with Error (direct imports); b01-1/2 (observed lookup rewriting), c01-1 (injectivity name), c02-1/2/3 (general validity proof EXHAUSTED, reverted), c05-1 (coverage), and c07-1/2 (opacity/coverage) are exit 1. No timeout, RSS stop, unexpected dependency rebuild, V or FULL. `PROOF-DISPOSITIONS.md` and the proof index give the exact nonpass boundaries.

## Exact evidence pins

- `dgamma-raw/l2r85/START.md` — `fe780fe63d083763a1c1c7cd39ea0c182b8cf94bd23a022fe1ced071ad7f9d87`
- `dgamma-raw/l2r85/C-ROUTE.md` — `178e35173a57ffc167592c0318e74eb4d76bda81a82bb3ebe110affcce2a8cf6`
- `dgamma-raw/l2r85/PROOF-DISPOSITIONS.md` — `481db6f11f563911ef90a14d7738d07d9a7f744ef1d4caafb87d2bfccd864a92`
- `dgamma-raw/l2r85/SOURCE-READBACK.md` — `f95bb5f6fc4a063900ce8685d0a5bbd66832e2f2850c3b298cd948262c3c498d`
- `dgamma-raw/l2r85/NEXT-LEAD.md` — `964336a903177b0b108c23e9904b759f3465cb47903f1b9503a482c2e7f2b3e6`
- `dgamma-raw/l2r85/O6-L2R85-AUDIT.md` — `c0a3666f400d2407acb183ff676b1e3c637940c9d4b2665ec5d27d347b2a149a`
- `dgamma-raw/l2r85/proof-index.json` — `3d9fb037b0ad84cdc44dce69d6b694b6331507a48c4788c42b2c382ae92d6d24`
- `dgamma-raw/l2r85/source-head.raw` — `881a815fddc4ce53b19539ec223d1069f04c4391a21528c056c3665a1bcdd401`
- `dgamma-raw/l2r85/source-ls-files.raw` — `016bc125410c679476d6c19e89103f3e1bb7eda0e3b40ef61905d1ee03cc6867`
- `dgamma-raw/l2r85/source-numstat.raw` — `65ed64118edaf56d08d36d454799042f59764ea2a647c86a9cdabff40277a146`
- `dgamma-raw/l2r85/source-binds.raw` — `c67d86ff8326cca268936a8d1fb8f45f55d0f9335216fc9d48c2fb803142caf7`
- `dgamma-raw/l2r85/source-blob-index.tsv` — `21218436f6f61dd3e94dd257ee5ddd97ed2a77a16426695e40232d1c0348b791`
- `dgamma-raw/l2r85/validation.plan.txt` — `f4a61d24a0363970c7dce49b80a40d917b15a271281662e315db7403e4744379`
- `dgamma-raw/l2r85/validation-changed.raw` — `200fcace15073e43358b25231ed729bb0a8445c8d966366bb79e68c03dec0683`
- `dgamma-raw/l2r85/validation-dispatch.json` — `77c408491365d3db6e1834d0f9b9ed6c4e734ee0bdba2dd8ed45af77a13bfdd0`
- `dgamma-raw/l2r85/validation-index.json` — `8954caab13ab49634c670d3e1000fdd53958fc71f0a9cc9cbaf6194a7f399d42`
- `dgamma-raw/l2r85/evidence-summary.json` — `0f2329cbd02c37f007d38d302510281e9f72263be939fcccd6e43e7f2bdce1bc`
- `dgamma-raw/l2r85/final-source-gate.log` — `068fbf5ab6d17acce933028d800c1b7b4371291cd338916efd373152e6e67104`
- `dgamma-raw/l2r85/post-validation-gate.log` — `c380d8fcc41cb10cf304b99ef3b2e924bf7fcd88f603b81e97b688730212f106`
- `dgamma-raw/l2r85/incremental.verify.log` — `b509d8f94cfaffbe16a9aaca2ed4674d26d2abc2d560f95b029df33de53a891b`
- `dgamma-raw/l2r85/current-proof-pins.verify.log` — `92b83d8e331dff6c0e629a59f2315f2ad8470917b71f4ccdb471fb50e2044eb9`
- `dgamma-raw/l2r85/d-package/dgamma/receipt.json` — `f65896cb1faf181a6d27273719ef2686f057120541004d5cb142b93df94dffa5`
- `dgamma-raw/l2r85/d-package/result.json` — `b27c23602e9b6988efd5b3befae16ba5b41c3579b654f5834457895bc73ad076`
- `dgamma-raw/l2r85/d-heavy/result.json` — `81c8e70ec9fa6c883ad5c2ea357dd7d63f6b069ff8792b2f2a5a7dcb3a04d58c`
- `dgamma-raw/l2r85/d-package.monitor.log` — `d0db11f9bac696fd2b416245fcbddb5c392c96665bcaebc8c70a5b260d6d858b`
- `dgamma-raw/l2r85/d-heavy.monitor.log` — `20fad634591b8e5f7bcb32e091503382ed183616e71d5303596417ee0750913f`

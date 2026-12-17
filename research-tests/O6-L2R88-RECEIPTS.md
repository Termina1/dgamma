# L2R88 — receipt index

Work-relative paths. `proof-index.json` maps all 17 native starts to exact candidate, receipt, native logs, RSS, monitor and commit disposition. `source-blob-index.tsv` couples the 15 new Git blobs to proof and validation pins. `validation-index.json` covers all D receipts and the 207 seeded package source/TTC pairs.

| Batch | Natives | Jobs cap | Guard GiB | Own Building | Peak RSS (B) | Max live peak sum (B) | First start UTC | Last end UTC |
|---|---:|---:|---|---:|---:|---:|---|---|
| `proof` | 17 | 1 | 18 / 48 | 17 | 2,320,547,840 | 2,320,547,840 | `2026-12-15T22:09:53.131873+00:00` | `2026-12-15T22:19:46.601784+00:00` |
| `d-light` | 11 | 4 | 18 | 11 | 1,800,945,664 | 2,949,890,048 | `2026-12-15T22:20:28.105175+00:00` | `2026-12-15T22:20:35.138686+00:00` |
| `d-heavy` | 4 | 1 | 48 | 4 | 2,285,436,928 | 2,285,436,928 | `2026-12-15T22:20:48.750560+00:00` | `2026-12-15T22:20:54.813722+00:00` |
| `d-package` | 1 | 1 | 18 | 0 | 252,313,600 | 252,313,600 | `2026-12-15T22:21:11.813607+00:00` | `2026-12-15T22:21:29.188572+00:00` |

Light natives and the seeded package used a 120 s cap; declared-heavy natives used 150 s. Longest proof and D were `L2R88FactorizeFromPrefixPhases` (2.468518 s and 2.274945 s). Only the light D batch had same-lane native overlap; the monitor checked import independence per process, with max four live natives and live-peak accounting inclusive of the terminal wait4 readings. No external lane native was sampled, signalled or used as evidence; intervals above support house timestamp correlation.

## Exact evidence pins

- `dgamma-raw/l2r88/START.md` — `b787d2ba76a5d315823f34a6a3365ff4ac287a59ba3fe384f0bb342ab1960c3d`
- `dgamma-raw/l2r88/PRIOR-REVIEW.md` — `c94ad47328ce46468c1aa4407a480c9fa8bad1199ff00c27c288c8b74886d2fc`
- `dgamma-raw/l2r88/PROOF-DISPOSITIONS.md` — `1c7f0841bba68f8240078e3e38b56dbe058fd3d2376b9cd9d26d20d8cb13a084`
- `dgamma-raw/l2r88/O6-L2R88-AUDIT.md` — `66bc6e9618e573950cc06b2cbe1fb8f152f40b39c20e5771b1cb84031be01f23`
- `dgamma-raw/l2r88/source-head.raw` — `ad0c5dc3e2eae7b1c5cbcea96861b90bb652ffbe3ad9bd53262b7993cd3c92af`
- `dgamma-raw/l2r88/source-ls-files.raw` — `75ac4c98d83064d9906a9eef47e99e854c618ee72067a774e75d5c37f171ef86`
- `dgamma-raw/l2r88/source-commits.raw` — `9fd8c04044d06958c2b4e828d54f857e51ad885b74e135da1f3c982e08d3803d`
- `dgamma-raw/l2r88/source-numstat.raw` — `87dd5a284ea9313530507b8ec12e1653331a514b81ef0e6b60645c042eff9e03`
- `dgamma-raw/l2r88/source-blob-index.tsv` — `cc7bc897fe1349cfceecd30eb65ed66b61993a96abe02158838e89f1bb92f87d`
- `dgamma-raw/l2r88/proof-index.json` — `7b3b78800f85649190e9d28609fdcf97402649ca4e69c566d7566ccf61b002a4`
- `dgamma-raw/l2r88/proof-pins.after-D.log` — `7d6373f18f545fc4b02a6c091f1b7040aac5b30b77a765f3b58a16ecbb3f9eb9`
- `dgamma-raw/l2r88/validation.plan.txt` — `25e0af704b03264bec481290bce5ee3b94e7c6388c9024b82625de7383aa38ae`
- `dgamma-raw/l2r88/validation-changed.raw` — `1bdf0d06d8c5f3d53ea199cbd06fb3a336c38e0a8d5cbdb474d43d6b8c6e8f5f`
- `dgamma-raw/l2r88/d-light.plan.txt` — `94c54c990031ff982180a8cc9d23a124bae04186a31fb6d54bcd8a66ff4c89da`
- `dgamma-raw/l2r88/d-heavy.plan.txt` — `571f459158039c69b681e5877f341fd08548efa5083a3b515e51cc88a12b6b76`
- `dgamma-raw/l2r88/validation-index.json` — `91a66c24cbc0ea8080bd2d015cd6e856b5d27e105ae011ca6be84e572aed5c29`
- `dgamma-raw/l2r88/evidence-summary.json` — `7f19abbbc43361c8a4171e0c445ac14031ee9e195bc1658fc9f84c5bca599ba0`
- `dgamma-raw/l2r88/final-source-gate.log` — `3d1f9f8975750f85bc4c1b0037f3140cec5b7ac465a063aba73003ec1f800610`
- `dgamma-raw/l2r88/post-validation-gate.log` — `0cd44ed2668965ef84587cae3a190adcea6ee8214bbccfb820dcdd6d8bad208f`
- `dgamma-raw/l2r88/incremental.verify.log` — `cd89512e82d93007b80ea8b864489ffdd965d35f21a5f33fc66a8b5a664daa53`
- `dgamma-raw/l2r88/d-light/result.json` — `77fd5837f4d2ec046be1363feecdaef02cd90c0127f5ebd66dc1e9508ce52d25`
- `dgamma-raw/l2r88/d-light.monitor.log` — `365e5ba5edcc1612c8f80161dd5b890bbcad93df6519244f72611990c0987c6c`
- `dgamma-raw/l2r88/d-heavy/result.json` — `abfa8bd1a2e3d325e305be24fb23f3d741b369bfeba5160a3710e4c2c0d1dc14`
- `dgamma-raw/l2r88/d-heavy.monitor.log` — `e3870516911cb33c66ad34d264d888dfde9b0d4b1682c2b95b96974296f61602`
- `dgamma-raw/l2r88/d-package/result.json` — `0c0ca03cffebd963ab16cc5f9bebfa5b408494c491386f5e157cf5abaecc23f7`
- `dgamma-raw/l2r88/d-package.monitor.log` — `2b4a0abe6d468d05a5bc5e7bedfbd03020019f503366982c75987a5f00709ce2`
- `dgamma-raw/l2r88/d-package/dgamma/receipt.json` — `f7c9376676ca32f9f103d46800bc705b6337b8bdb9c6444192cafaba9588a22b`

# L2R89 — receipt index

Work-relative paths. `proof-index.json` indexes exact candidates, native receipts/logs, sampled RSS and commit disposition. `source-blob-index.tsv` couples the 15 new Git blobs to proof and D receipt pins. `validation-index.json` gives the complete D and 207 seed pins.

| Batch | Natives | Jobs cap | Guard GiB | Own Building | Peak RSS (B) | Max live peak sum (B) | First start UTC | Last end UTC |
|---|---:|---:|---|---:|---:|---:|---|---|
| `proof` | 23 | 1 | 18 / 48 | 23 | 2,487,943,168 | 2,487,943,168 | `2026-12-15T22:28:10.356150+00:00` | `2026-12-15T22:39:40.162415+00:00` |
| `d-light` | 11 | 4 | 18 | 11 | 1,742,110,720 | 3,010,805,760 | `2026-12-15T22:40:05.595533+00:00` | `2026-12-15T22:40:09.693791+00:00` |
| `d-heavy` | 4 | 1 | 48 | 4 | 2,465,234,944 | 2,465,234,944 | `2026-12-15T22:40:16.262925+00:00` | `2026-12-15T22:40:25.467385+00:00` |
| `d-package` | 1 | 1 | 18 | 0 | 252,329,984 | 252,329,984 | `2026-12-15T22:40:32.932841+00:00` | `2026-12-15T22:40:48.927588+00:00` |

Light natives and the seeded package used a 120 s cap; declared-heavy natives used 150 s. Only D-light had same-lane native overlap; the monitor checked import independence, with live-peak accounting inclusive of wait4 readings. No external lane native was sampled, signalled or counted. Intervals above support house timestamp correlation.

## Exact evidence pins

- `dgamma-raw/l2r89/START.md` — `fcaf557af18bc59da428d84bbcbcde9efbf0092a86b237c863acc8d3f412ba4c`
- `dgamma-raw/l2r89/C04-OPACITY.md` — `146bb2675e9e0841668feb316952057a7ecfc7f51012783b444e67466924a2e7`
- `dgamma-raw/l2r89/PROOF-DISPOSITIONS.md` — `2a1886e56aa1309ddc6d486c093c739c3a6ee2a33c6d7ed8502728f6b829b57d`
- `dgamma-raw/l2r89/O6-L2R89-AUDIT.md` — `654191c92e3a1c53b95319785a8a3e9744405ac6857617f39caf39b62719937d`
- `dgamma-raw/l2r89/source-head.raw` — `4bafddff1d91173fa734a6ba4f44502a014ea5e84b7ef095f5fb5e5bed491e22`
- `dgamma-raw/l2r89/source-ls-files.raw` — `068be43964409c786824d211ceffcfed28932c2be8c19a1ee0bf2a9d706fdbb3`
- `dgamma-raw/l2r89/source-commits.raw` — `a6398c84cd1252cd2e79ebab527ba4d6f8be20da8047eb922b572de079090865`
- `dgamma-raw/l2r89/source-numstat.raw` — `e90d967db7284c7d9eaa5d8a8eb21a6fcfcbe27586f03b4080d57da749960506`
- `dgamma-raw/l2r89/source-status.raw` — `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`
- `dgamma-raw/l2r89/source-blob-index.tsv` — `51bc382c69e03033076ebf0ba2ab6755130a5c56ade2f278fc7b104818132095`
- `dgamma-raw/l2r89/proof-index.json` — `928d08e36beacc8ee918f9b3fa9872480610d84808f511cc9cec5ca40e9dde59`
- `dgamma-raw/l2r89/proof-pins.after-D.log` — `5e28a56d2444bdb1e5d8e363faa7b3ac5e5b1c701dbc21179e1f1f1187921b02`
- `dgamma-raw/l2r89/validation.plan.txt` — `4591260104aafee35a58aa09c4e20a5380f8b12432ae01ac64742aa0c71def88`
- `dgamma-raw/l2r89/validation-changed.raw` — `7db995c945ef6a6b57ba291af82b824ef2b589e3b8c73149da8c19f0c50537e3`
- `dgamma-raw/l2r89/d-light.plan.txt` — `f56bbc6b1f32aa47698ac9fa148492e56d3495da2447c98e9a9f16727162ebb2`
- `dgamma-raw/l2r89/d-heavy.plan.txt` — `2e375c8252ebce72888d7962b18052f9a1f03f1a92ff63b856c45cafd5fc9674`
- `dgamma-raw/l2r89/validation-index.json` — `c1fdbfbfe0fdf8dc0d5f73829c584d5642d47ae74ed7823b5cb2ad99282869e8`
- `dgamma-raw/l2r89/evidence-summary.json` — `59ed7a94ee91696e638b235179b880b6033416b6a511d4c69544dff1fa663577`
- `dgamma-raw/l2r89/final-source-gate.log` — `fcc8cc2edd122925b7b16cacf7598bb3d6ed3f116aac5f8f887f5187bf849c46`
- `dgamma-raw/l2r89/post-validation-gate.log` — `dddba3101de74cabd41272ec7d0fb9fd2061ac34000f6cb9d05904399572f441`
- `dgamma-raw/l2r89/incremental.verify.log` — `3d6089db467b0cb66cd8dcbcd95b415b8fd3aaefe246bb602c7674646d84784f`
- `dgamma-raw/l2r89/d-light/result.json` — `aa21bddcf553cbfc3d40f2c4c990555073d0ebe4fe0e408f169b0662b814847f`
- `dgamma-raw/l2r89/d-light.monitor.log` — `f9f6d2ac04d933434cc0bbd99224c6ca19186b12ae58ef388fe6525fb2d78d31`
- `dgamma-raw/l2r89/d-heavy/result.json` — `b7f6c9a637317477d1daccf93b3df2756bc81e3d578154e3fcdd3608ce2a5ce1`
- `dgamma-raw/l2r89/d-heavy.monitor.log` — `2503a8159579586ea0c0ec9f64ded67354de1c976831d1b73737e338074a19c2`
- `dgamma-raw/l2r89/d-package/result.json` — `dac2abe31412775f626c047625389c6514e92a23c1996c06731116bda9d439e2`
- `dgamma-raw/l2r89/d-package.monitor.log` — `5b771c9b14c8b076340af80876817da850353049ad5a18907e0bdd7679202ea0`
- `dgamma-raw/l2r89/d-package/dgamma/receipt.json` — `336bf2366b547022b1667b6aa759a8ed6de8638f6c2690a4debcafa8356b7c1f`

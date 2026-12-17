# L3R13 — receipt index

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/l3r13/`. All intervals are UTC. Each individual receipt pins source, TTC (or seed set), stdout/stderr, exit and peak. The verifier log pins all D and package receipt hashes.

| Raw path | SHA-256 | Scope |
|---|---|---|
| `start.txt` | `9506e0406bc9b2dd76d8ab9973ef793e1ed7cd453d6b0e772d226fcece7662ed` | Prior accepted source, published seal, UTC start/checkpoint/deadline |
| `start-gate.log` | `eb405debabdd0c958147360f6216e862cb56c2909f57c2907bc8110b8c43765e` | Clean HEAD/tracking, production, R205 and census before proof |
| `L3R12-REVIEW-READBACK.md` | `8381ff7449a0404b1ec417550cb6a13dc08627d6860cddfb06a7831e07a240a3` | Prior regular review: ACCEPT/no P2 |
| `SCANNER-DEPENDENCY-READBACK.md` | `73207feb33e9543a152fe9e1dbaceebe94ae7aa36124296d1fd6c1a145af7a8b` | Pre-use source/path audit of genuine scanner producer |
| `A13-preflight.txt` | `8c6244e88e33cde90d8f649ab1c6c4c7b5f0137debc7ee2ab0933ec142133b5d` | Formatting preflight; not a native and no proof credit |
| `l3r13-proof-index.json` | `d13e1bc8e2e4a2f8e32ae4dc0f0b722634f976bad12bb00e6709c5739d376e63` | 51 proof starts: 39 bound, 12 nonpasses with actual source, streams, RSS, parent and commit pins |
| `l3r13-proof-git-readback.log` | `89aff9039ac5218c5068da10bdd5b0876eff5e069675c74ed6a396252c1bdc39` | Bulk ordered commit/parent/path readback |
| `l3r13-proof-current-verified.log` | `4d73ca5b6c50b6fc48b127c17bea8981ccc8c4ff1ddf18aac312cda03c257b73` | All 39 proof receipts verified before final D; SHA pins still match after D |
| `l3r13-source-gate.log` | `a0cc879c592ca2bd84ac82c0ed449ac8e4639914d67673e0a3a17468ca18ba44` | Clean source, unchanged production, six hashes/three spans/four holes and census |
| `l3r13-validation-plan.txt` | `8cdfa9df4a47dba71a441fb5d9da14585e3d99c30f31e20e826501813c5d2adc` | Exact change and transitive-dependent closure since `5bc1c6af` |
| `l3r13-validation-stages.json` | `d45d12585b8f17169bba9ae0c15e1ec0d4ddaa185c16481157eb14dc321be38b` | Light-before-heavy topological guard split |
| `l3r13-incremental-verified.log` | `011d36f1b4249957dacd3121c6533500eb3b6135bb0c0ce2baf62333e0ca9dc2` | D39/39 and quiet seeded package/207; pins each qualified receipt |

| Validation artifact | SHA-256 | Native interval (UTC) | Count / guard / max peak / max live-peak sum |
|---|---|---|---|
| `l3r13-package/dgamma/receipt.json` | `bfb338ee1571d372ed9c67007c4edc592de56d68fac597e31f69d33f5eba9fba` | 2026-12-15T03:25:58.694888+00:00–2026-12-15T03:26:15.986207+00:00 | 207 quiet seeds, zero Building / 18 GiB / 1,029,308,416 B / 1,029,308,416 B |
| `l3r13-d-00-g18/result.json` | `9f4e3a879bfcf6426b0338eb9c2e55072c02902e9d7d961a6381b43c55239074` | 2026-12-15T03:26:16.397196+00:00–2026-12-15T03:26:21.088648+00:00 | 20/20 / 18 GiB / 294,371,328 B / 751,075,328 B |
| `l3r13-d-01-g48/result.json` | `12530076576d49e3ca97c02576a1a628bbdde44a56205117d2229b0b808e0516` | 2026-12-15T03:26:21.339090+00:00–2026-12-15T03:27:06.809706+00:00 | 19/19 / 48 GiB / 5,934,546,944 B / 5,934,546,944 B |

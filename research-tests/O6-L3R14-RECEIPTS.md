# L3R14 — receipt index

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/l3r14/`. All intervals are UTC. Each individual receipt pins source, TTC (or seed set), stdout/stderr, exit and peak. The verifier log pins all D and package receipt hashes.

| Raw path | SHA-256 | Scope |
|---|---|---|
| `START.md` | `1cb7ce6d85402d448065bc88b2930ab9b5887beed5faed02f86d73b4329426e1` | Prior accepted source/published seal and UTC shift clocks |
| `START-GATE.log` | `4ffe9b774191d6bc15b6923dd86408a93556e7fc7ac4fc32850abf09b4bd7abd` | Entry Git ownership, production, protected hashes/spans and census |
| `B13-PARK.md` | `9c12f492387cff0eec9b74182423eab82e1c1f04aec11d631d116f41a0471598` | Projected type-list seed parked and reverted |
| `B16-PARK.md` | `d0ae86044e4d2eea1ca510eb4cb126934cc81cc0980bf3ba1d2f3ff30be14e20` | Combined source tuple parked and reverted; unary guard ruling |
| `B18-PARK.md` | `006ee76d2caea2b3112a24e4d8b388aefde148aabbcbf33edd52480b048f749b` | Direct Child3 proof-family application parked and reverted |
| `B25-STOP.md` | `27710a99a9f6082174ede8a23bf2e02612157f52d94b4b31f9dceb9ccfce7114` | All-site readback exhausted and reverted |
| `B26-STOP.md` | `a17f7ff15791b2a9355a92d57cd7207a10b71083da7d3404d783db2c5836ec10` | Separate numeric suffix-coordinate proof exhausted and reverted |
| `C24-STOP.md` | `425aec305f2f6543b31ad5a38229e4ddf499889ac944dfed0104a481ba6e26d2` | Exact reduction placement exhausted and reverted |
| `PRODUCER-DEPENDENCY-READBACK.md` | `9a2288f939b5fc5867d40b809f847930cd8ad027ab8a3931d37a1d5fea2f989a` | Pre-use O10/O11 path and forbidden-call inspection |
| `PROOF-INDEX.json` | `2c1f668cbe92a904611161ed0e55828bfef09cb7482cb2e56f2f1c26881d8221` | 82 starts, 59 bindings, 23 nonpasses; receipt/source/log/peak/exit/commit pins |
| `PROOF-GIT.log` | `5d9a54e4b039d8bb45e7ba7af3ed2156980dd2107d47963e6c196e38c5898080` | Bulk ordered Git source and parent readback with receipt footers |
| `PROOF-PINS-VERIFIED.log` | `f69c145f9a9b919b2fac024645801392bae3fb4fa8542d2c6546eb3740c72872` | All 59 guarded source/TTC receipts current after D |
| `SOURCE-GATE.log` | `418645ab2fd87651f340f2a273f1e7055dd72b9204eac58050a3d46a98f9d8e2` | Clean source HEAD/base and unchanged production, protected modules/spans, census |
| `VALIDATION-PLAN.txt` | `072820bb9ec0334d10bccf50242a9665eb934c9478ea9fb758963006b8cdd6b7` | Exact changed + transitive dependent closure since 8995a959 |
| `VALIDATION-STAGES.json` | `94ff916aa0df51f69d3fa15c27add734e3ae5630f2ed41244c55725fd38a2f15` | Topological light/serial-heavy split |
| `INCREMENTAL-VERIFIED.log` | `a446ac486a7884b23f8b5b8b3d7d1ac908ee72695e81d6438258f3ebad0ee1ea` | Distinct seeded package, fresh D59/59 and individual receipt pins |

| Validation artifact | SHA-256 | Native interval (UTC) | Count / guard / max peak / max live-peak sum |
|---|---|---|---|
| `package/dgamma/receipt.json` | `54b84b8b549da0edaed648c09a75e5d6efb51f773165519eff8e6c00ad2e4f2c` | 2026-12-15T04:45:28.686853+00:00–2026-12-15T04:45:45.564236+00:00 | 207 quiet seeds, zero Building / 18 GiB / 1,029,275,648 B / 1,029,275,648 B |
| `d-00-g18/result.json` | `3b73dc0b12f4939e39b69e825f62776faac0e678ec23e634e26654c527f1e3ea` | 2026-12-15T04:45:45.996460+00:00–2026-12-15T04:45:51.005202+00:00 | 36/36 / 18 GiB / 311,869,440 B / 821,133,312 B |
| `d-01-g48/result.json` | `273d912ad131587d0424c322aea4cf05f9cd5a07f5ad443353f65090e123fec6` | 2026-12-15T04:46:03.297672+00:00–2026-12-15T04:47:03.922937+00:00 | 23/23 / 48 GiB / 9,720,037,376 B / 9,720,037,376 B |

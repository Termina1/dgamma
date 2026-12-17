# L3R16 — receipt index

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/l3r16/`. All intervals UTC. Passing receipts bind candidate/source, TTC or package seed set, attributed logs, peak RSS and exit. Nonpasses retain raw diagnostics and need not produce a TTC. Checked universe: base `f29fef659d73ad7be7fcbfc85b08f24eb64a5c36` → source `afaaafe79b67b26f6432a035ed14d63116fb1e8b`.

| Raw path | SHA-256 | Scope |
|---|---|---|
| `START.md` | `ed2ffd80f9b2c285601767c6748803dd384beb16d285c2051131923d615ebdfe` | Inherited acceptance/publication, entry/checkpoint/deadline |
| `L3R15-REVIEW-ADDENDUM.md` | `e0f4b82922fa539527ce9ac528724689ca8d7e4c8babb5bd4098f58179030d12` | Special review; all three P2s paid additively |
| `PROOF-INDEX.json` | `55239abe7e9b1e94610c6e2cae17a7991a88718e4cdcf6f3c7769fb7d2f71485` | 47 proof starts, 37 guarded binds, 10 nonpasses, all individual pins |
| `PROOF-GIT.log` | `39a71f3a8f34cd7fe41ab718b9791fe7a22a91bc4203570a4b65189a972bdffc` | Ordered source parent chain and receipt footers |
| `PROOF-PINS-VERIFIED.log` | `7bc45e898e5342cffbc3c366d560cdc0a817c5ed5cdeae45cacf5a8e70b9eeec` | All 37 successful proof source/TTC pins current after D |
| `SOURCE-GATE.log` | `61499b3437f3ce2f356cd7533b78c60bf1449c2d15a43b402fb573a6690c8596` | Clean source head; production / freeze / census checks |
| `DECLARATION-PATHS.md` | `34ad230ff49593e7f4d67585132c255bb55cd7e2665f83773061e03e0d268df5` | Manual exact CP3 telescope and actual producer/consumer path readback |
| `VALIDATION-PLAN.txt` | `058195988e3716baeb10a04d4bb321fc15e8e27d1047d523e8ea8be995e1de3c` | Exact changed/new + reverse-transitive dependent closure |
| `VALIDATION-STAGES.json` | `0104e1cef3c8f1eaae624d7fe35a53b6ff0ea7ac4ecccdea89980a4b68621516` | Topological mixed-guard groups and all receipt hashes |
| `INCREMENTAL-VERIFIED.log` | `ab51c640b6d10edd2873d32c567e7d9c8a3d98398016a3df1034242acc20798d` | D37/37 + quiet seeded package/207 |

| Validation artifact | SHA-256 | Native interval (2026-12-15) | Count / guard / max peak / max live-peak sum |
|---|---|---|---|
| `package/dgamma/receipt.json` | `c501f0ed922fcec92029d526f87e154fc2357ca030944d4c2138ab085ffedb3b` | 06:22:19.002416–06:22:36.653538 | 207 quiet seeds, zero Building / 18 GiB / 1,029,275,648 B / 1,029,275,648 B |
| `d-light-1/result.json` | `daebed66ab971af79f443b99eb046c56521c2b8938b8e29c7b7f18064582dbc9` | 06:22:37.071321–06:22:40.513261 | 15/15 / 18 GiB / 517,636,096 B / 952,631,296 B |
| `d-heavy-1/result.json` | `712cd6884f60a0a0fa4762dd9adffdbb57c0c68e557609f8ca6acec89f2eda74` | 06:26:11.898546–06:26:39.252189 | 16/16 / 48 GiB / 1,108,312,064 B / 1,108,312,064 B |
| `d-light-2/result.json` | `7456381b51d138bcc155d4b693745771ddcf4ff2c4b9b49edd2478100e8ccc28` | 06:26:39.457032–06:26:40.741978 | 3/3 / 18 GiB / 303,546,368 B / 303,546,368 B |
| `d-heavy-2/result.json` | `1648990769ee88b2cf1c5ce4c4211564844dd2af31887949a4c9a1a79f0f74fa` | 06:26:40.962376–06:26:53.225411 | 3/3 / 48 GiB / 2,003,386,368 B / 2,003,386,368 B |

| Selected declaration | Guarded proof receipt | SHA-256 |
|---|---|---|
| Exact CP3 Type refutation | `a03-1/CP5L3R16ConfluenceCandidateRefuted/receipt.json` | `3f6cb78f8cc9db522d77613ff3a343fb044e75c87ce09b62d6ddda357c424d85` |
| Alternate identity inputs | `b08-1/CP5L3R16CrossedIdentityInputs/receipt.json` | `c1db1fcb80c6252f166b5a0a8f1357125586169bb6af253a80da17094cfa8e6b` |
| A9 necessary image | `b16-1/CP5L3R16CrossedActualA9ForcesStamp/receipt.json` | `c9d16dcb0db62fb1a444f6f36bb2e01a628ebab3699aa18cbccbcf5ad67f8d80` |
| Exact endpoint at identity inputs | `b18-1/CP5L3R16CrossedAcceptedIdentityEndpoint/receipt.json` | `073b5ec5cf8ff328e70d18671bb131addaa87a37e57a44eeb3c652ea1a023168` |
| A9 + coupled exact target impossible for any maps | `b19-1/CP5L3R16CrossedA9CoupledTargetRejected/receipt.json` | `59bea1b67a99d84ee712f27be974e32d2ca05be49417eb19a14c97aab8bf1cce` |
| Resident closing row excluded from survivor arm | `c03-2/CP5L3R16CrossedResidentClosingGap/receipt.json` | `c567b3094a5166a82fc142651c1ec557ec22a1bb364d1c4812bbd59f606af516` |
| A9 excludes authentic historical match at that birth | `c08-1/CP5L3R16CrossedResidentBirthMatchRejected/receipt.json` | `d8dffc20a087423d7cefb18f59272dfca07ef1d5c9f4778a215e66c58399840b` |
| Actual childful identity row from history and observation | `c12-2/CP5L3R16CrossedOneControlFromHistory/receipt.json` | `29237fccbc5f968d0b67588b12d6b1556be4fcf0e47115916cba9919db91096b` |
| Successful coupled target needs original historical stamp | `c15-1/CP5L3R16CrossedCoupledTargetFixesStamp/receipt.json` | `b81616a2dc7ba2775660d9aabbf5d6f6d3e6fc06b55402ecb83991e94d7c2696` |

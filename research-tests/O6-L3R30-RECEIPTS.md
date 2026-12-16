# L3R30 — receipt index

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/l3r30/`. Times are UTC, 2026-12-15. Source `22166dff4fa40b31b635dc559b500ddd3d54d3f0` → `3a64fdc8162dcb5e8e1d279959bcd768d94ff8ed`.

Proof interval `16:23:27.787765`–`16:31:37.338245`. 19 starts, 17 guarded binds (7 A, 3 B, 7 C), 2 uncredited elaboration nonpasses. Largest passing peak 1,846,722,560 B; largest nonpassing peak 315,637,760 B.

| Raw artifact | SHA-256 | Scope |
|---|---|---|
| `prior.txt` | `176c7cd3ee648f3db09c69449b3e02e0443efb03fd7df22834651cc9b60012ef` | Recorded prior verdict and shift times |
| `L3R29-REVIEW-READBACK.md` | `ba9bf3b13e5c43bb98ed7a0f52f01d60bf11d7d1b296990b950e820a5eafa4a7` | Additive prior independent review readback, no P2 |
| `SOURCE-HEAD.txt` | `9c00f2fba143cd373217ae5e9f22daa37b70bd8732dbf13932b59f3672751679` | Source HEAD, tree and tracking base |
| `DEPENDENCY-READBACK.md` | `f232a3357c2f2b581efaae96ca93183caca899f2c739c79cfa896874886cb3b9` | Exact declaration indices, search and protected references |
| `SOURCE-CLOSURE.json` | `402f7d53ec1149eed77874bb7e604b81deed8812c6ba1831a2433950470fed29` | Tracked textual closure, source/blob pins, protected and search scan |
| `SOURCE-GATE.log` | `80b4017dc9e053dae3cf55b5e695fb3918beb0df11c6bbd23e4c9135f06afe17` | Clean source, production, R205 and census |
| `PROOF-GIT.log` | `22da29c437838bc0e2dfc0c238e4f7e21fe52044f4338780912fe779022b3816` | Guarded ancestry and receipt footers |
| `PROOF-INDEX.json` | `e6b80f62043be01b2fc7a9acb40d9599b3754f3571d9e1861f38fafdc051f411` | All 19 proof receipts, pins and dispositions |
| `PROOF-PINS-VERIFIED.log` | `882199319e70fc5ba8f15f0d9df0af1d203a5abf0577e5d52ae166d5672b8f92` | Original 17 passing proof receipts verified after D |
| `VALIDATION-PLAN.txt` | `2ac21afcf83af9ba07d3a227be6d102bc829a9cdba5531d31ade214afb6cb129` | Exact incremental closure |
| `VALIDATION-STAGES.json` | `d4570d8c67a710e613e8937f508db530cdef05b1e790e2540959b56d6958b931` | Native times, guards and overlap bounds |
| `INCREMENTAL-VERIFIED.log` | `2ca0ce70bdf1f8f779d451bee335da523f2867b47ecf4395b348ee19583f506b` | D17/17 and separate quiet seeded package/207 |

| Selected checked result | Proof receipt | SHA-256 |
|---|---|---|
| Physical right generated removal at ordinal 19 | `a04-1/CP5L3R30RightRemovePacket/receipt.json` | `2e55224f5c3e7ae6d4e95b2d1849e752a57de1521a8ef38b50789d03004b6f18` |
| A9 exclusion at any historical bijection | `a07-1/CP5L3R30RejectA9/receipt.json` | `8615dd7eec7837d7a9e788c89c4081bf2ec947007f2b1b6e41078a02ff605cfb` |
| Exact crossed fixed-premise exclusion | `b03-1/CP5L3R30CrossedFixedBirthRejected/receipt.json` | `a189a8a6d0f91227f270e0ad35193a4a1c233e8a29d8fc3421927eebc98177e6` |
| Actual live rosters of any admissible input | `c03-1/CP5L3R30InputRosters/receipt.json` | `d9485888cc8aba05682b04146dd5312fbb4f32efb5950973baa1a91a0fb8dece` |
| Finite matched-peer exclusion | `c06-1/CP5L3R30NoMatchedBirth/receipt.json` | `ce45a95191e3e3378f09cabec7c7d1d729e7917f06dea18183a547dc4b2c9529` |
| All-input fixed-premise exclusion on the exact pair | `c07-1/CP5L3R30EveryFixedBirthRejected/receipt.json` | `6c5e5bea5187c213f6c71ce010ef7520f0b2e247b028116a5765f24fa85ca79e` |

| Validation artifact | SHA-256 | Native interval UTC | Count / guard GiB / largest peak / sampled peak sum / conservative peak sum (B) |
|---|---|---|---|
| `package/dgamma/receipt.json` | `fcc588b7a5bea610090ce78a8e2edcd8218d184988abb1bf0ca3356222b6db09` | 16:32:12.734582–16:32:30.266339 | 207 seeds, zero Building / 18 / 1,029,292,032 / 1,029,292,032 / 1,029,292,032 |
| `d01-light/result.json` | `b700e6b6667dbde4ad0402f3d418bdee27878de9955f6a0b2fbe7cb699495cab` | 16:32:37.465312–16:32:37.966798 | 4/4 / 18 / 263,110,656 / 263,110,656 / 997,228,544 |
| `d02-heavy/result.json` | `d584095c36730ee3bf5fd5a8755eee98dca68d78de5675e2240bfc5cfa2e8bfa` | 16:32:44.534052–16:33:29.098391 | 13/13 / 48 / 1,869,807,616 / 1,869,807,616 / 1,869,807,616 |

Light checks reached four pairwise transitively import-independent natives, confirmed from their actual intervals and the import graph. The conservative bound sums terminal per-native peaks for overlapping intervals, including subsecond checks. Guard-48 validation was serial. Package is a distinct invocation, not a D target.

## Uncredited starts

| Native | Disposition | Receipt SHA-256 |
|---|---|---|
| `a01-1` | Exit 1: Undefined `transitionCount`; direct CP3 import passed | `cbd49bfb81909e53d5b276bc764fb1a11342bca5baa760ae83f5f0fd5981afcb` |
| `b02-1` | Exit 0 with Error: Undefined transitive `L3R7CheckedWord`; direct fixture imports passed | `a14bd65dea0f8cc46c424e97504f9ef360458e8e89f8b09342753b7f5544cfc5` |

No dependency rebuild, cache refresh, unsafe proof, inherited exhausted retry, or aborted native.

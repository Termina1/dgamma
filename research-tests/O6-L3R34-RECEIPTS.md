# L3R34 — receipt index

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/l3r34/`. Source `e9c20d5c282773391a5bf3fbb5629f137d3a6afc` → `447f0e371aaff52c1f3c6f1968e7898d849191f3`. All timestamps UTC, 2026-12-15. Proof natives `18:51:32.097901`–`19:32:25.973736`, 30 starts, 18 guarded binds, 12 nonpasses. Largest passing proof peak 1,791,246,336 B; largest nonpass 13,718,306,816 B (B11-1, bounded timeout, never a proof).

| Raw artifact | SHA-256 | Scope |
|---|---|---|
| `PRIOR-ACCEPT.md` | `e70e37f28a9d6d851d68883cc9ba321368f8702fca4a826ee62835f245bec093` | Prior verdict, verified seal and UTC clocks |
| `L3R33-REVIEW-ADDENDUM.md` | `e3261a85b871cb86c92b6ead221bbe3616e0a18af8df1d00702446345ced0fc7` | Adversarial review P2, additive only |
| `SOURCE-GATE.log` | `ad38066bbedb2dbc487fa8183e82c5d3c889be6bf8dca93f6eefadd1711aa2ae` | Clean source range, production, R205 and census |
| `SOURCE-CLOSURE.json` | `52830afff5e2a34391c902007be818a10615388261a78f9093049cbf80953c7a` | Tracked textual closure, source/blob hashes, protected-term readback |
| `TERM-PATH.md` | `650330824601954ec46aaf0bfb7660bdcb3a0e985f8f2a673f1c5ed10f456314` | Manual term dependency readback including C02 conditional |
| `DECISIONS.md` | `a5ab4d1a64c435e07d6b6d7d8bf9b9a49bbb8b7d72f5e788c6a105c1c6c05830` | House approvals and exact stops |
| `PRODUCTION-SEED.sha256` | `c0d1fdec62eab91e46ffe7ff45a2b4a355da0386dd7ecbfb3958915f6ed6ef2c` | CP4SupportSolution source/TTC reproduced by quiet package receipt |
| `PROOF-GIT.log` | `ba9af42ee283eb9e5745596b21f02b18d278d310834141bbfea84992eb4d0b76` | 18 one-declaration guarded binds |
| `PROOF-INDEX.json` | `969b0d02d830e2211a9467d3c1e2f5344653ce1be2ee2e467701b0207cfa544e` | All 30 real proof starts, stream and physical receipt pins |
| `PROOF-PINS-VERIFIED.log` | `0a4f48db7b30b592dab0af5b0dbd2a917872958a5c67fd0b0aad6744ebf8f88f` | All 18 proof pins still match after D |
| `B08-EXHAUSTED.md` | `85d21a6f4703debb479125ebd5b3ee66a97846a96e0c359796a7c7cae6245647` | Closed matched pair 3/3, removed |
| `B11-PARKED.md` | `5f807566bd5957972ed822b41313b2bd74ee64248882cd620341aed3e647ddcf` | Exact indexed forward 2/3, removed |
| `B13-EXHAUSTED.md` | `81528711ee5f5eec0cba234a0b90d4930744a782e2b1cc49149bd319541f999c` | Literal forward demand 3/3, B stopped, removed |
| `D-PLAN.txt` | `9da0ce9b7f36f84ac9431d4ead8516d542c70f4ba20572ab747639ad6b16fc65` | Exact monitor incremental invalidation closure, 18 targets |
| `VALIDATION-INDEX.json` | `fc05126e2c58003df4266cb4e3dfdddc9293642abffb72f481255ec289d8b162` | D18/18 plus package/207 and every receipt hash |
| `FINAL-VERIFY.log` | `0ff0edcd067bd0d8026750f8a57f760f7f9e26d780e0f1d8663a1470a55ef849` | verify.py --since verifies D closure and package |

## Selected receipts

| Result | Raw receipt | SHA-256 |
|---|---|---|
| A05 native stamp scan | `a05-2/CP5L3R34RightStampedTail/receipt.json` | `28473f875846969007f8704b768213dd9653c094c7bc34dc1cb7b7226e2dd30d` |
| B05 actual right resident | `b05-1/CP5L3R34RightResident/receipt.json` | `69d464f0a90813bedde36b1b8210e040bc9365b166008236fd2bdc770af738bb` |
| B07 bilateral birth alignment | `b07-1/CP5L3R34AlignedBirths/receipt.json` | `89b19de8a6bdad6c5b28c4146c4064a06ff4c274f9d0fcc2dcb0417140241c3c` |
| B12 generic record assembly | `b12-2/CP5L3R34InstallBirthDemands/receipt.json` | `035d78ebf3bfa687d5eb140f0b4d4a275fe40296f1dc0b7d15d3c6b2307e81f4` |
| C01 conditional exact application | `c01-1/CP5L3R34ApplyFixedCandidate/receipt.json` | `d167d5abaacf3895cd0a2e6505a525678acf19ad7da747f072c53a69c1d0acef` |
| C02 conditional contradiction | `c02-1/CP5L3R34FixedCandidateConditional/receipt.json` | `97c37fde33b51e1b73b3ef632fc4ef1d2e59653f68503aae2070325ac96dcdc2` |
| D C02 | `D/CP5L3R34FixedCandidateConditional/receipt.json` | `7b25cc0d933a7bb3bb3dffb2d8eb9f8bd29332f92dd301ea6df80f884a9b11d4` |
| Seeded package, no Building | `PACKAGE/dgamma/receipt.json` | `403c0cf44a96b53feb11731ca067d1b53064f5e876b13921ea1be41fba5673c9` |

C02 source SHA-256 `4f9a622d527e6654b5fc8910a7b80e3c3b0286e68e17e76b03aa265282873732`, TTC SHA-256 `c35b6bed362361b9db9dde270e4cd78b03980e7973f212119bae54cd9bf62011`. It proves a conditional and does not supply the R18 antecedent. D and package natives `19:33:04.609238`–`19:34:21.786194`; largest D peak 1,782,611,968 B. D serial guard 48; separate package guard 18. Every credited research check had one own `Building`, no `Error`, exit zero and fresh target TTC. The package had zero `Building` and verified all 207 source/TTC seeds.

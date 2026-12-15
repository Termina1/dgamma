# L3R36 — receipt index

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/l3r36/`. Source `6f9575bfa5a95d525ed0c43daf3095bc419b0a2f` → `199eef49620b396ab61c647486e750cf207c7abe`. All times UTC, 2026-12-15. Proof natives `19:55:00.155014`–`20:24:25.448166`: 37 starts, 27 binds, 10 uncredited nonpasses. Validation natives `20:25:05.193467`–`20:26:59.491969`: D27/27 plus separate quiet seeded package/207.

| Raw artifact | SHA-256 | Scope |
|---|---|---|
| `START.md` | `e93b9f6a624c63c586454567be12570cf7de0ddea0b1e6d9674f568e7761ba17` | Prior verdict, verified seal, entry and shift limits |
| `L3R35-REVIEW-ADDENDUM.md` | `f1e7288f0158c2e87380a1e6fb778cd1365732a8edec0d2b57356f8a3b063f60` | Prior independent review; no P2 |
| `SOURCE-GATE.log` | `00e370ed9b604a8d7fac8abc7a3045ab84cee2990f6a7b61a828a49c9c09ca5f` | Clean source range, frozen hashes/spans, census |
| `SOURCE-IDENTITY.json` | `330a528d30541c27811bceb63005f91580763ae03f3d28c83a65bd65e8c1a58a` | Source identities and exact full-index diff SHA |
| `SOURCE-CLOSURE.json` | `d128ad96d6829589604d4b735f418b5d5a2d87b6d97c26fa48d6396b7bc73a46` | Tracked textual closure, source/blob hashes, protected identifier scan |
| `TERM-PATH.md` | `9f0c51afe1e60f860f59a0c32995fcf9cd58f8fc5690dc252fa8fe29ba706907` | Manual decisive term and type readback |
| `STOPS.md` | `0e1322f86d4912c69942dfd3ef9973ac2d5b43eb8a2bdb27b8ae0ffdad4fed6b` | C13 exhausted and fully reverted; no credit |
| `PROOF-GIT.log` | `fb2480a4daa36a8a840c476ff4c5f0a5b159f31ca626eca755b4feef188feec0` | One declaration per guarded proof bind |
| `PROOF-INDEX.json` | `6cd28e73521ee7b85ec6c0053c13da962713e5a6ad1cbe29d8d3b4e65f3cc5d9` | All 37 proof natives and proof/stream pins |
| `PROOF-PINS-VERIFIED.log` | `8f2f84b8d5c1fe93bad2aa5afb5f76031c087c9d847381d693b3fd36071de643` | All 27 original credited proof pins current after D |
| `D-PLAN.txt` | `8d58bcc0d0c6b9587e87d1e4baa0e0029c9ef3d0caa19f5bb69a5525a67d3e22` | Exact changed and reverse-dependency plan: 27 |
| `D-ASSIGNMENTS.json` | `2452b2ad7dcce90121497dba3d50317c085931a2d0057ed83769e0c6519ad63e` | Plan/guard split compared with original proof receipt pins before dispatch |
| `VALIDATION-INDEX.json` | `5f99ebc158d4c5cc603362f5ba25a084b174fe443038e2ad2d8502c330f544d7` | D27 and package receipts; CP4SupportSolution seed pair |
| `FINAL-VERIFY.log` | `52572d9ee38bbbc03968790bc9aefe99159c92a1d728bed5202780899deb2437` | Exact verify.py --since validation of D27/27 plus seeded 207 |
| `NEXT-LEAD.md` | `8a07b80e9d5d7733016dc4d9b5d8483acebc0f23f2fdfa6f35f7f193eccafa8a` | Prospective research only; no new authority |

## Selected receipts

| Result | Raw receipt | SHA-256 |
|---|---|---|
| A03 exact resident forward image | `a03-1/CP5L3R36ForwardResidentImage/receipt.json` | `fe2d8aebb222257402e415804bf2c21d314217c46cdc3706942c1553598a6ab0` |
| A04 exact resident backward image | `a04-1/CP5L3R36BackwardResidentImage/receipt.json` | `181ad8978b51f66c7fdf5708bd58a07515e3963f85c8279fe96efff5cdf335f1` |
| B06 neutral actual reader | `b06-1/CP5L3R36ReadResidentRetirement/receipt.json` | `9a4a8fedd9f4e5d113c4cf67557576568c72817259264d9f9869035c99de2abb` |
| B09 authentic stamped retirement | `b09-1/CP5L3R36ResidentRetirePacket/receipt.json` | `fc7f6d27aed38af817b8386fdfe731748490f149aade3f35323c376c3dc66f49` |
| C09 actual equality under bilateral A9 transport | `c09-1/CP5L3R36RetirementBitsAligned/receipt.json` | `205942fa70ea31aa4a001e7d394363515ae0c9e589c78ecca3ed7c3d10ce4637` |
| C10 general actual forward query | `c10-2/CP5L3R36ForwardQueryRetirement/receipt.json` | `bbe836976ae724b110281ee733e2bf53a400484852cf31219e238c7b5cf1cf96` |
| C11 general actual backward query | `c11-1/CP5L3R36BackwardQueryRetirement/receipt.json` | `13cf59b153b0205b8001f41d021e39e5c2cae515cfb734909aee68187d3ff65e` |
| C12 exact R33/R35 fork control | `c12-2/CP5L3R36ForkRetirementRejectsA9/receipt.json` | `9fffd8c6a54cdeaf17bf025f07bdf32bfb484cafeea730276c3ad547ffe0bce9` |
| C13 third start, uncredited monitor timeout | `c13-3/CP5L3R36RetainedRetirementControl/receipt.json` | `0e2e7ae38960442a1fb7de28a3d3a065646418ab9790632bf52e5355ef42ecd1` |
| D C12 | `D-heavy/CP5L3R36ForkRetirementRejectsA9/receipt.json` | `76607175a88978d0c1679a3312bd900efa8c04f0c47fe145d39ab7234babf27e` |
| Separate seeded package/207, no Building | `PACKAGE/dgamma/receipt.json` | `d4a758e9c674434eaffc03d3caa0a3e5e305837cd759b6f497689fc387b131d6` |

Largest passing proof peak 3,380,199,424 B (C12); largest passing D peak 3,426,009,088 B (D C12). Light monitor largest live-peak sum 1,043,120,128 B, including terminal wait4 accounting. Each credited research check had one own `Building`, no `Error`, exit zero and a fresh target TTC; source mtimes restored for D. Quiet package had zero `Building` and all 207 unchanged seeds. C13-1/C13-3 were timed out and reaped by the monitor, with no TTC; C13-2 was a compiler diagnostic, not a proof. No dependency rebuild or refresh.

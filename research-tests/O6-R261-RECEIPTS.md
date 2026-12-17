# R261 — proof and incremental receipt index (2026-12-15 UTC)

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/r261/`. Base `633a1f272c99c0dcc557fd76eac041eb5c345bad`; source `e76dab46396e708d21b64e0f358a2d59347a8cac`, tree `24b9506e61ebc7e8e505ce7f73869c799811252b`.

- **Proofs:** 26 serial monitor natives; 21 guarded binds (A7/10, B5/5, C9/11). `FINAL-PROOF-INVENTORY.json` pins all candidates and native receipts, including streams, timing/RSS, source/TTC for passes and the guarded source commit. First native started 12:43:20.672760, last ended 12:57:48.480368. Peak proof RSS 11,522,408,448 B. B04-1 recorded an older-heavy-monitor wait before its own start at 12:51:16.874585; no other-lane signalling or lock.
- **Rejects:** four exit 1 plus one exit 0 with compiler Error (C04-1). A03-1 reserved identifier, A03-2 transition as-pattern index mismatch, A03-3 inaccessible `middle` on an executable dependent reconstruction: **EXHAUSTED**, reverted, no lexical fourth. House separately authorized A04–A08, actual observed head with typed negative branch and erased structural inspection. C04-1 missing direct defining `R259StepRefusal` import; C06-1 Nat equality direction. C04 and C06 passed on attempt 2. No dependency rebuild/cache-refresh, timeout or RSS stop. These rejects are compiler evidence, not mathematical refutations.
- **Separate package:** 207 original seeds, zero `Building`, peak 1,031,028,736 B, 12:58:17.499160–12:58:36.511818.
- **Incremental D:** 21/21 actual changed/reverse-import closure. D01 (7) light, up to 4 pairwise import-independent validators with dependency ordering; D02 (14) declared-heavy, serial. D ran 12:58:47.589098–12:59:55.643026. One own `Building`, no Error, exit 0 and fresh TTC per target; every source/TTC SHA matched its guarded proof bind. D peak and maximum live peak sum 11,522,310,144 B. No FULL, repeated D, forbidden rebuild or migration. The final source-tree gate recorded only the historical 3 untracked paths, production/R205 pins, census `[1,2,0,0,0,1,0]`, and no compiler candidates.

```text
23d2e0598bc065d42073d16fdbcaac7051434e63715de0bf207f405d19b3acc2  entry.txt
de2982546fbeddb500e0baa737a702632a0ed65cfeb2fbde0ff329aa1d92c20b  FINAL-GIT-SOURCE.gate.log
f75b1cacb20ec644a223290223206d07dc6bd175b106b42a7dcb05f86d32caa7  FINAL-PROOF-INVENTORY.json
e66b3bfec6b2366716b48782deb1e557c37c62fde8e36614d5a2ca9a760a9237  FINAL-VALIDATION-INVENTORY.json
2cc720421bdc6bc383db610a24b821259e8d15cbcc55af5e5446349f505d6aee  FINAL-D-PLAN.txt
81e5f4d23f9c57e3a2806c1a0e0fc6f7e79b21a3fdfaf7df1b2f905f49d39f86  FINAL-D01-paths.txt
65d14fa161e88a24d5d03274d3307ef4b91048cb355a715cafea3d87d6173791  FINAL-D02-paths.txt
c5e8947834bb488f46fb29336cc12608d1f5466b62e03033c92e542fb15a600a  FINAL-PACKAGE/result.json
7e1fc5af25dcaa88b6223e23d77aaeb5a71d89c52cc6346ee27529a142266aa3  FINAL-PACKAGE/dgamma/receipt.json
67421f7241473e623694b66713dfa5104335da959ad471b19de44cf9a4fea7bd  FINAL-D01-18/result.json
f07bf543a5db2e852f080a7598b002cc0558f3f9037ef36c83e9cfcdd77435be  FINAL-D02-48/result.json
9f75115688596542770338146a149a95f1a9250a562f51b3a34f2b955145d9f9  FINAL-INCREMENTAL.verify.log
6c3ad8ce59301b793cbb8100edba35a6109f097ee682bcc2afe114f609a501e4  A03-1/R261ScanAdvancePrefix/receipt.json
ecf2e886f2a14cd3c8e8b21918b090858be8614e48e37c6de7f98a415a59c7dd  A03-2/R261ScanAdvancePrefix/receipt.json
62787f6b80094cec6dcfe8bb8e8201d578104317b9493e613eb6d9a3a8cb4e4a  A03-3/R261ScanAdvancePrefix/receipt.json
eb3fbf3687b0d9f3a1fd5900c5a6dd451c0c0a8296ce99e4e9b3e8a09632fef7  C04-1/R261RunEndsAt/receipt.json
fee2abedb3fb8d59f042fd118907e1f222c81ab083d7ea4eac33512fdfef6cd9  C06-1/R261WordTargetInterval/receipt.json
```

```text
INCREMENTAL OK 21 + package/207 633a1f272c99c0dcc557fd76eac041eb5c345bad e76dab46396e708d21b64e0f358a2d59347a8cac
```

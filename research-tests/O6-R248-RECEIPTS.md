# R248 — proof and incremental receipt index (2026-12-14 UTC)

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/r248/`. Base `c9d6db43a03f1ebdc9ec4e0ca9c60d1a87dbc13a`; source `641f6fa44140a23a6fabb7baa94cce776044bd05`, tree `334ecf3324e99fb4e098cebcf48066a27d75a581`.

- **Proofs:** 87 actual natives: 64 checked binds (A16/B24/C24), 17 exit-1 own-Building diagnostics, 6 exit-−9 timer stops with no Building. `FINAL-PROOF-INVENTORY.json` includes each original receipt and output hash, exact candidate target, guarded bind SHA/commit, times and memory. No V, queue-only nonstarts, or retry of valid final receipts.
- **FINAL-PACKAGE:** separate quiet seeded package/207, zero `Building`, peak 1,031,012,352 B; ended 23:41:21.772484 UTC.
- **FINAL-D18:** 30/30, up to 4 pairwise import-independent; peak 10,814,816,256 B, maximum live peak sum 25,542,246,400 B. Last native 23:41:41.630421 UTC.
- **FINAL-D48:** 34/34, serial; peak/live sum 27,373,404,160 B. Last native 23:48:38.443594 UTC. No light target depends on a declared-heavy target in this closure. All 64 D natives had sole own `Building`, exit 0 and fresh TTC. The incremental log below identifies each exact verified receipt hash. No FULL.

```
95a529dbf52859fdf649094bd47a5e7e42642b1c5da18f0c1f36ed900bf271a4  start.md
fe1bd52be17caef9c80df757b08606bef97f5ca09cf9470715cd8bdabc5e7602  parked.md
14a89e922b035bd19cec610e8f7fc6fa63a8a4f99c1b14d8bebeb3042c2ffdfd  FINAL-PROOF-INVENTORY.json
8b844f678153a1a22c043b953ef23f5df7ad76aea0cfc34e13374d6f46aa89ee  FINAL-GIT-SOURCE.gate.log
98e7672d10cb596090acaa67a0dbd9bf951e57295e92a36c9b379501e099814f  FINAL-GIT-POST.gate.log
8b929e72b6549e6134d62cf1dd2203b550a623fe04ba73bd284e362a9521d582  FINAL-D-PLAN.txt
a2941f7c5eb27a00423bbfe4878ecc98b77b98c68e0a6ba23d43abc9fc60a5cb  FINAL-D18-PLAN.txt
537500eb11bd51fafdd2181f8a583a25d5e88ad499eec9368774241df4cda394  FINAL-D48-PLAN.txt
ff6c58a53147950ecbebefbb038effc12e1df58c9be114b66a6dafe747f12b60  FINAL-STATS.json
5b5249c512064d1845b9a7c7cb5c4e70f7164f2141c6b8fc28fc87c0db389f04  FINAL-PACKAGE/result.json
8a80a69da38b07c4bf6ec054ec20331926ee89a034dcf4cd5a9744f3b54f3e3b  FINAL-PACKAGE/dgamma/receipt.json
db5d99d1c7db8c8d19b04d2ba0e5830e215726415dc58dcca18569c7aedbddda  FINAL-D18/result.json
183ef1c610b862aa2e74ae2b9e07350a14661c8676dcf1c6c572b62e17e7fa74  FINAL-D48/result.json
be002b81af5bf59c7099f48b3ef99a6c4cd98eadfac64d62f838a0578d619701  FINAL-INCREMENTAL.verify.log
```

```
INCREMENTAL OK 64 + package/207 c9d6db43a03f1ebdc9ec4e0ca9c60d1a87dbc13a 641f6fa44140a23a6fabb7baa94cce776044bd05
```

# R252 — proof and incremental receipt index (2026-12-15 UTC)

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/r252/`. Base `208882fb7605088d82a2fea62afff8b1f9d0c844`; source `5d3d96cb5e2fd4774236d36eb8e01d4752ec6b7c`, tree `e385c5456523c8ac1e39999cb17280f45a334354`.

- **Proofs:** 68 monitor-spawned natives; 56 guarded bindings (5 A, 25 B, 26 C). Uncredited: eight exit-1 own-target diagnostics, one exit-0 own-target Error, three timers (B17-1/-2 and B22-1). `FINAL-PROOF-INVENTORY.json` records exact candidates, receipts, output/source/TTC hashes, RSS/exit, UTC times and any guarded commit. Maximum bound peak 7,113,736,192 B; max including rejects 45,945,225,216 B. Last proof ended `2026-12-15T05:52:34.931249+00:00`. All 56 bound TTC SHAs match final validated TTC SHAs. No rebuilt dependency, V, FULL or repeated D. Monitor heavy-queue messages and lane observations remain timestamped independently; no other lane's process was touched.
- **FINAL-PACKAGE:** quiet seeded package/207, zero `Building`, peak 1,031,028,736 B, end `2026-12-15T05:53:29.425215+00:00`.
- **FINAL-D01-18:** 20/20, up to 4 pairwise transitively import-independent natives, peak 644,202,496 B, maximum live peak sum 1,101,119,488 B, last `2026-12-15T05:53:44.196089+00:00`.
- **FINAL-D02-48:** 36/36, serial, peak and max live peak sum 6,577,913,856 B, last `2026-12-15T05:56:28.818062+00:00`.

All 56 D natives passed with a sole own `Building`, fresh TTC and exit 0. They exactly cover the incremental invalidation closure, with no older reverse dependents. `FINAL-STATS.json` pins every D and package receipt; the verifier log records each checked receipt. The source and postcheck logs pin production/R205/census and tracked/index cleanliness.

```
13b2a454d695b9fc4fba97f8a5ebb458e079291807b7147f671962d484e3f3ef  START.md
9226a53716352e271c43c4185d192f18bbb2adb999c37434979e803c47e05939  B17-RULING.md
dac4cf2d67e9244d4954f8ad25629f21cf3ac8701890529c9c7f78e94e41d7a6  B22-RESIDUE.md
e987ea798e17c2c61d2889a511e68a71aa27dc9738902d38a47428278ae52a45  FINAL-PROOF-INVENTORY.json
75fa4d58ed829d692221ca4456914f086f8f5c37aa0b702c703725af890498f2  FINAL-GIT-SOURCE.gate.log
16db751679974b137cec3a7a965ecfa946eb8186adffe4479f52dca13bb18bd6  FINAL-GIT-POST.gate.log
cf9d5b10936359e65249fdf7b3301127fe610511351bc607b1ff4a788fffb45f  FINAL-D-PLAN.txt
69ef485dadbd6c7c317e947efc84d4148b7928e8c326959caea6ca80b7ba648f  FINAL-D-BATCHES.json
4377c31fd32f415dc05915d7ad227857cc201e99821248c776444d4eff5b4dce  FINAL-STATS.json
324e9278c4826b7d8ecda95757e71ce2a5e4ac746fd0c452086ea7a4adb871dd  FINAL-PACKAGE/result.json
b80211e4030dfbf5d6bb5a152231681c3ef035f978d5c2855e6c1492c59128b1  FINAL-PACKAGE/dgamma/receipt.json
2fef357c491e4c8ab80354afde96c70420796fc02cb9af64c5370a65cae94847  FINAL-D01-18-PLAN.txt
a365f6c407538adb803e35ab7393eb14fe219ff2448eb2a394d1fb0616cff848  FINAL-D01-18/result.json
62c4a2191c178bf4d957c3fa3bc579e5733813ff1bbd66b70ae8d881aa9338dc  FINAL-D02-48-PLAN.txt
79a851f60752ab51f2e7398ed0998cea8376e91aad43692bb16bac31bcf634a3  FINAL-D02-48/result.json
e1a7841076ccafb8b16b77a25b1430f14d31fabf17bbd6808340edc0bfb6f5f0  FINAL-INCREMENTAL.verify.log
```

```
INCREMENTAL OK 56 + package/207 208882fb7605088d82a2fea62afff8b1f9d0c844 5d3d96cb5e2fd4774236d36eb8e01d4752ec6b7c
```

# R253 — proof and incremental receipt index (2026-12-15 UTC)

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/r253/`. Base `ea4c07bccf4d54462ae3db2f6f301f0255319e5e`; source `a93b40249b1adb71ca37562e7bf568b981708375`, tree `ab047787083399c040f631d239023012f78f5eaa`.

- **Proofs:** 75 monitor-spawned natives; 44 guarded bindings (A 13/27, B 10/16, C 21/32). Uncredited: 22 exit-1 own-target diagnostics, three exit-0 own-target Errors and six timed-out checks. `FINAL-PROOF-INVENTORY.json` records sources, candidate bytes and receipt hashes, bindings, output/TTC SHA pins, RSS/exit and UTC. Maximum bound RSS 4,657,315,840 B; max including rejects 35,675,176,960 B. Last proof ended `2026-12-15T07:19:55.016365+00:00`. Frozen returned projections and fixture readiness were not inferred from resource failures. Source reverts/residues are in `A-STOP.md`, `B-STOP.md`, `C-RESIDUE.md`; R252 review in `R252-REVIEW.md`.
- **FINAL-PACKAGE:** quiet seeded package/207, zero `Building`, peak 1,031,028,736 B, end `2026-12-15T07:20:47.248536+00:00`.
- **FINAL-D01-18:** 19/19, up to 4 pairwise transitively import-independent natives, peak 4,282,335,232 B, maximum live peak sum 11,360,354,304 B, last `2026-12-15T07:21:24.357280+00:00`.
- **FINAL-D02-48:** 25/25, serial, peak and max live peak sum 4,656,889,856 B, last `2026-12-15T07:22:15.184328+00:00`.

All 44 D natives had one own `Building`, no Error, exit 0 and a fresh TTC; their source and TTC SHAs match guarded proof pins. All and only the incremental invalidation closure, with no older reverse dependents. `FINAL-STATS.json` pins all D and package receipts; the verifier log records each pass. No dependency rebuild/V, FULL or repeated D. Monitor waiting messages record timestamps separately; no other lane's process was touched.

```text
72c874c9fd76b00e56e2e3307612a80457932424b34082ff3039843ce05a0b0e  opening.txt
9ae1b2ae68a464064ede1976c4b8e1e8ebf2b0f95517037077bdac83cbfdb763  R252-REVIEW.md
6dcdc6766558ebe10e8a4a76d86d09a899819f44425c3d12fe3ecd44333600b8  A-STOP.md
323227c8f38ac147728f6440715987a5c483cd2f61cb66835d20399258f9be5c  B-STOP.md
fd4aaa81b22ec5bf38475bca791be0895b7049966bbb46572e425a7bb5581f00  C-RESIDUE.md
0522731c66fe9b1a311fb839b9a7f906775bf20dc39b73d0f39a1ddba8aa74c0  SOURCE-CHECKPOINT.txt
fe2ec1daada831854bc6d0284ef4a71818a5ec584f0e47b44526517d5666a218  FINAL-PROOF-INVENTORY.json
ae7a46aa6888eabd40bf7c173e2801224f4a07adfc0f6d7a818c6e2dd9c2f716  FINAL-GIT-SOURCE.gate.log
748956e8c2c31bb6630c9976de039668f42f7eca1970b22729192fe119d8d78a  FINAL-GIT-POST.gate.log
a3dff2d2369e2a2f63b18331f1b2e180cb8e533bbe454fe0dba8f39cf284d02d  FINAL-D-PLAN.txt
0a15f8a34579d72d80fd4a20a9e37a2b9a9926d82cc493c2cabe740534706072  FINAL-D-BATCHES.json
b98dc58c9aeea744619203656f38fd560d909ad617281004cf27ce56a8b8233c  FINAL-STATS.json
71aabc8342c7b8e63c1b5d50333cdfb4970c37d9dfb223d0bced98b77e1921db  FINAL-PACKAGE/result.json
4d738d1d3eee91bb329a2263bf3f408779236eef017d7a14fa407ad07b9c0c8d  FINAL-PACKAGE/dgamma/receipt.json
47e09747c28ac52f837a85d1a291421a174a37d8e9eea08220bbb7e94085a40c  FINAL-D01-18/result.json
ee1c8060cab75b32642a60d53e9213d0ccb2117f493de3a17ea976657a0d7c76  FINAL-D02-48/result.json
263833c8c04156d7c83052b05ed829cfae9d2bf91d9470b8e412701d969b6557  FINAL-INCREMENTAL.verify.log
```

```text
INCREMENTAL OK 44 + package/207 ea4c07bccf4d54462ae3db2f6f301f0255319e5e a93b40249b1adb71ca37562e7bf568b981708375
```

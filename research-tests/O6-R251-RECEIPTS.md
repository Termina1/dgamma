# R251 — proof and incremental receipt index (2026-12-15 UTC)

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/r251/`. Base `00d321913b77247181c2bc8517946bd55fb0d06b`; source `078b3df9959aca90237c20cbeab43650e1bbf419`, tree `3107e91ed70ddc1dbdf3ee96ba167add2e255787`.

- **Proofs:** 75 monitor-spawned natives; 58 guarded bindings (20 A, 18 B, 20 C). Uncredited: nine exit-1 own-target diagnostics, one exit-0 own-target Error, seven timers. `FINAL-PROOF-INVENTORY.json` records exact candidate and receipt paths, source/TTC/output SHAs, peak RSS, exit status, UTC times and any guarded commit. Maximum bound peak 7,059,619,840 B; maximum including rejects 26,341,588,992 B; last proof native `2026-12-15T04:38:01.925989+00:00`. No dependency rebuild or refresh V, no FULL, no repeated D. Heavy queue messages are logged as observed by the monitor, not as intervention in other lanes.
- **PACKAGE:** quiet seeded package/207, zero `Building`, peak 1,031,028,736 B, end `2026-12-15T04:39:17.278176+00:00`.
- **FINAL-D01-18:** 29/29, up to four pairwise import-independent; maximum process peak 673,185,792 B, maximum live peak sum 1,465,122,816 B, last `2026-12-15T04:39:28.791079+00:00`.
- **FINAL-D02-48:** 1/1, serial; peak/live peak sum 637,353,984 B, last `2026-12-15T04:39:36.271885+00:00`.
- **FINAL-D03-18:** 4/4, up to four pairwise import-independent; maximum process peak 664,092,672 B, maximum live peak sum 828,588,032 B, last `2026-12-15T04:39:38.006499+00:00`.
- **FINAL-D04-48:** 24/24, serial; maximum process peak and live peak sum 7,054,835,712 B, last `2026-12-15T04:44:09.370995+00:00`.

All 58 D natives passed with a sole own `Building`, fresh TTC and exit 0. They are exactly the invalidation closure, with no older reverse dependents. The verifier log identifies every receipt. Source and postgate logs pin production/R205/census and tracked/index cleanliness.

```
7ae4c79f030a9160a4a6936b27fa7c1a66ac85cceb5b65e6c5e4974d83a36c7c  R251-FIRST.md
fe1f450e165fb288004cdfca6ed2fa13c94232024004e98586facf4767ec02eb  R250-P2.md
14aa1c1f1990a22ee270db14c2ce63c0c7582a4fcd0d0e940c420aea3fc8e4ab  C21-STOP.md
fbf701d1188d7029b5e2915101329723a50a8cbefd554df12c5ebdc21a04d6e2  FINAL-PROOF-INVENTORY.json
4420aaf5903a25b6ae0d0830637840b4c63173a8dd0a39acd90a2ae95304e02e  FINAL-GIT-SOURCE.gate.log
d435dcfc0b46c7bce2653d4863b561fa62313650799b09113fc35b4b36aedeb9  FINAL-GIT-POST.gate.log
dc77b2af23aa86898457c379deeae18cd17aca6b631f67cecd0c79afa7ef9e8b  FINAL-D-PLAN.txt
f25b59b50c5e7315420174d84ca11273d661dde386e457e57ffb2656f665cdb6  FINAL-D-BATCHES.json
9bd31d555344f90d3186ed19135faf30a031083c28eb27387bc5d394a6642d25  FINAL-STATS.json
e3579cd1cf8c94408d358cabdd1ec9d53a5cde6fa015cebb0e41ea7d2f92375b  FINAL-PACKAGE/result.json
11125bafd246be93da9f0eb7c934cb1a5eff9c9f38e849a42cf7b2918f176748  FINAL-PACKAGE/dgamma/receipt.json
1415b0d1975a34089dabaad1bde8d2866b333c9414e3d88db0e0f1779414ba2e  FINAL-D01-18-PLAN.txt
e9d4d11541e5147d0f1c609910af43c8471152fa7fbf0ae113566974b24c868b  FINAL-D01-18/result.json
4708b69fa21fb3656e33bf3c4d03fe59d43e84dfbc532f34d3d9ab5104a27f60  FINAL-D02-48-PLAN.txt
14c17335c8489cd04a747be15e52cfe88df278d198910591f0191e3411c0fd7c  FINAL-D02-48/result.json
f9c31a69f5b4ac766daebb11f29da3be55539530c3a6002d65d8001988fd2784  FINAL-D03-18-PLAN.txt
0e69033dca7826f8fdbe4b3fb80504da6546c4e4f6d35316ebda4d76e27dc5d8  FINAL-D03-18/result.json
2bf27689e1f250a380fcabe42ab1d99d505ad3e8902b37b2b087bcf8216c3468  FINAL-D04-48-PLAN.txt
4c34415fc312697b5278f6d6ed3cfc7a676950c1368feed68b172465a40072a3  FINAL-D04-48/result.json
422199e5169f730223ae10dbb03a4b1cc99aac42210a5d9f14a8b4bfd13bb429  FINAL-INCREMENTAL.verify.log
```

```
INCREMENTAL OK 58 + package/207 00d321913b77247181c2bc8517946bd55fb0d06b 078b3df9959aca90237c20cbeab43650e1bbf419
```

# R250 — proof and incremental receipt index (2026-12-15 UTC)

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/r250/`. Base `8f0eda125545d196600f4c23c1a6231163528bfc`; source `31fefac1f83c7f50fa4dea26a7b6634865faef10`, tree `cf031b91c4dbb904c8e398ad90ab97758f9758f5`.

- **Proofs:** 93 actual monitor-spawned natives; 61 bindings (18 A, 26 B, 17 C). 32 uncredited (21 exit-1 own-target diagnostics, two exit-0 own-target Errors, one legacy dependency-rebuild rejection, eight timers). A rstrip preflight rejection was not a native. `FINAL-PROOF-INVENTORY.json` pins exact candidates and receipt paths, source/TTC/output SHAs, peak RSS, exit status, start/end UTC and guarded commit when bound. Largest bound proof 6,986,219,520 B; max including rejects 23,039,950,848 B; last proof native `2026-12-15T03:33:52.318227+00:00`. A01 dependency route was abandoned, no dependency-refresh V or retry of that route. No new FULL.
- **PACKAGE:** quiet seeded package/207, zero `Building`; peak 1,031,012,352 B, end `2026-12-15T03:35:11.102883+00:00`.
- **FINAL-D01-18:** 20/20, up to four pairwise import-independent; maximum process peak 940,933,120 B, maximum live peak sum 2,023,407,616 B, last native `2026-12-15T03:35:31.192169+00:00`.
- **FINAL-D02-48:** 40/40, serial; maximum process peak 6,987,874,304 B, maximum live peak sum 6,987,874,304 B, last native `2026-12-15T03:38:43.847901+00:00`.
- **FINAL-D03-18:** 1/1, up to four pairwise import-independent; maximum process peak 4,428,742,656 B, maximum live peak sum 4,428,742,656 B, last native `2026-12-15T03:39:06.348526+00:00`.

All 61 D natives passed with a sole own `Building`, fresh TTC and exit 0. No repeated D. The 61 were exactly the invalidation closure, with no older reverse users. The verifier log identifies every receipt. Source and postgate logs pin production/R205/census and tracked/index cleanliness.

```
1c50a5b5d923bd6975eb44fd9bc3403f27618445a7fd885e99d665e168c2f80f  prior-verdict.txt
5fe9392bd3ef07879842b7e77c0784c88ae4be55015abcd24fc159c46b654046  DECISIONS.md
c83097dc1621730f3209066cb7cac4781a0f369285668b48a19d6b63c4ad735d  A12-STOP.md
0748a90eb81b3ad64ec9f0efc9f2c07c5347284ecc930ec17672866274702f77  A16-STOP.md
1d7b5bdc8a573f2d61f276aa2fd4df344f4815d847d42a53597fe6635c920c57  A17-PARK.md
2850d13e4643f40245ab5c6c7bfdd8f24ca821d3fe5ea966c622653e8932dcb5  A24-STOP.md
93a8582b8d98b6c43923ed3348c25245ee8d451dd0e7c4da23599180676d730e  C18-PARK.md
151a22deee2b65aef87b1e06d9f7158b0de0cae04988637facf14e81f17c9a0f  FINAL-PROOF-INVENTORY.json
955c252dab17557c7dd46c6d22bbda76eaed77e35f397b019fe7c36efa4325f3  FINAL-GIT-SOURCE.gate.log
6babb8c481df23dad1a03855876dd2e5d3e247fa63560bd533c37d14ab28f870  FINAL-GIT-POST.gate.log
bdeae36ceb0c13fe30785bad58ea4633b1534fecf304cf86da0156083ebc522d  FINAL-D-PLAN.txt
93d49ce7e142d010cc1788568021d229b4b4c34db62ccdad676d9acaac41ad7d  FINAL-D-BATCHES.json
f16762372f6c795fdb51bfde1b3db36830dcd8df56f33d31065dc88998c3c18a  FINAL-STATS.json
068dabe6c18c650e90f87565c4638cf1b816b6049a9db0377041200544ca72bc  FINAL-PACKAGE/result.json
c33a97ce6115071ab0c7994d7b8841d9597a6fbbeebd95e47295450ffc404d3f  FINAL-PACKAGE/dgamma/receipt.json
7491d4f6c55b1581ab4316ad69dbd428785774c510873eb537aba841ccb297a0  FINAL-D01-18-PLAN.txt
38d49e775d180a8b28b551ffb10db8cc391070642e6216e6eed2c5f33f463428  FINAL-D01-18/result.json
8a496c2ae0996171baf1e5b030a35c67cb18968abc4c7d5b4fc95736ee00742b  FINAL-D02-48-PLAN.txt
0bc398cea2b8eff7eb68f2a891b79d35d7c172657199558b8134c01324b0fd72  FINAL-D02-48/result.json
bad00c5db47e1bed486d3e8bf0824faf61664366c2ab6238980c040af4b7e5e3  FINAL-D03-18-PLAN.txt
2a9414a4a21f638420e760a7a671e24a7dedbf12fc03cbc849ffb0f65371af22  FINAL-D03-18/result.json
3e0e8af0126b6e660543bfbae2b50ff4b1f02684c0514fdaae681811c7b938b6  FINAL-INCREMENTAL.verify.log
```

```
INCREMENTAL OK 61 + package/207 8f0eda125545d196600f4c23c1a6231163528bfc 31fefac1f83c7f50fa4dea26a7b6634865faef10
```

# R279 — proof and incremental receipt index (2026-12-16 UTC)

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/r279/`. Base `5d37d8a97f628d7c0df033c64b279f24d8617019`; source `fefe343eeefd8bd8092f9c1958527d1f4f951715`; tree `7be7a4f0486fd9ef06349f9eef1d14eb1f555155`. Full-index source diff SHA-256 `1a8fa7977abce321844adcae22ab53499f92665ef09f4723cac83878fa189cb6` (`FINAL-SOURCE.diff.raw`).

- **Proofs:** 30 serial monitor-owned starts, 22 guarded binds, 21 current paths and eight rejected natives. A6/B2 (plus one authorized B01 prefix-body supersession)/C13 current; 708 inserted lines. First actual start `00:55:16.118978`, last actual end `01:12:09.574331`; proof peak 4,597,989,376 bytes (`B01-1`, historical source). `FINAL-PROOF-INVENTORY.json` pins every receipt, candidate, streams, RSS, dispatcher log and any guarded commit. B01-1 and its supersession B01-S-1 both have their own guarded bind logs; only the latter is current.
- **Native rejects (zero credit):** B02-1 prefix inversion stuck under the lexical helper, B02-2 at indexed selected-name refinement, B02-3 at moved membership reduction; exhausted and reverted. B03-1/B03-2 missed direct defining imports; B03-3 passed with `CP5O19UntouchedCoreSpike` and `R278OwnedReached` direct. B04-1 lacked `R278MeasuredSelectionPair`; B04-2 exposed differing dependent block endpoints in a homogeneous equality; B04-3 used a dependent endpoint/tape/block equality but lacked the direct defining module for `expandedRun`. B04 exhausted and reverted, B stopped (no B05–B07 natives). No proof-level semantic negatives from these diagnostics. Early attempted verifier calls on B02-2/B03-1 correctly stopped before touching Git; final passing attempts have separate bind logs. No timeout, dependency rebuild, V refresh, or interrupted native in this shift.

## Incremental validation

| Output | Credited | Native interval UTC on 2026-12-16 | Max recorded monitor `livePeakSum` (bytes) |
|---|---:|---|---:|
| `FINAL-PACKAGE` | 207 seeds, zero Building | `01:13:06.523593`–`01:13:23.517068` | 1,031,028,736 |
| `FINAL-D01` | 4/4 | `01:13:29.990260`–`01:13:31.412236` | 8,114,307,072 |
| `FINAL-D02` | 4/4 | `01:13:47.644125`–`01:13:49.336813` | 8,861,532,160 |
| `FINAL-D03` | 2/2 | `01:13:54.682581`–`01:13:56.461489` | 6,825,476,096 |
| `FINAL-D04` | 11/11 | `01:14:26.574861`–`01:14:44.294883` | 4,361,846,784 |

These are receipt metrics (including terminal wait4 accounting), not claims of a continuously measured concurrent RSS maximum. `FINAL-D-PREFLIGHT.log` establishes the exact invalidation closure (21 new paths, no historical reverse dependents), pairwise import independence of D01–D03, and serial guard-48 order in D04. Separate seeded package was quiet and did not re-elaborate `CP4SupportSolution`. All 21 validation source/TTC pins match the corresponding current proof pins; `FINAL-PROOF-VERIFY.log` rechecked them after validation. `FINAL-VERIFY.log` ends in `INCREMENTAL OK 21 + package/207`. Source and post-validation gates confirmed production identity to `452420c73c59a6af2d204cafa6e722b3a0fff995`, exact R205 baseline SHA-256 `79f806ae3bf19782a6b57c80a296bd3b0f1d97371bb0878ecea9f9e724629420`, six protected modules, three spans, four verbatim holes and census `[1,2,0,0,0,1,0]`. Only the historical three untracked paths were observed. No FULL, repeated valid D or claimed new production compilation.

```text
b3a724f376dd6fb2d3dfa7e3aba7a73dc34d2fc3435fa31bc845782fda982ba6 ENTRY.md
4a7ebfee27ffac0a0e430f45b15bc6fd088754a2632881ff0119d1e74c5f3502 PRIOR-REVIEW.md
915992e72e846e409c6a6c1d727416e136e2fcc4dcdc2cb9003063de7b7e6929 SCOPE-RULINGS.md
592c8ef4eaae539b575d06dcec8c22ed3e26e23de2c4cd01566505ff640f62fa B01-SUPERSESSION.md
1a11e5854b6cd2fe749b250e6b15b15a1d00618b846044ca2c287820ca3a344a B02-EXHAUSTED.md
d8ea4520c141218221a0554f0c735b604ed041a73661f8c677f9c28c23b5aaea B04-EXHAUSTED.md
94a8456f9193b79e3d20f0a52a0886b3dc642cf7ea033a06fa3411e4515c4c19 PRIOR-SOURCE-INDEX.txt
03a8a5de34f1840016e034a001afd28cbcedfdd0ccf2cadeb50dcc4aac59ec69 NEXT-GENERAL.md
1a8fa7977abce321844adcae22ab53499f92665ef09f4723cac83878fa189cb6 FINAL-SOURCE.diff.raw
6502cbc76ec9a54872a57c135068c8bb704ca561072c03df64bd98184bef5858 FINAL-GIT-SOURCE.gate.log
4eaf7f5e90df20eba4dec18ab2e8222ea63e048ad8dbdb019aa104553cdce559 FINAL-GIT-POSTVALIDATION.gate.log
1595a8500cc32e370439a6cc667db72eb827a36fcfc3d979b1ac25c252a1277f FINAL-D-PLAN.txt
c6ffed4abe3bd26d4cb3666303cd75df85d6755f0c080777a2fe4ef7dae44cc3 FINAL-D-PREFLIGHT.log
c71bc2ece2157a6f06db1fb12ae233487fda3f5b433916e7eb9be0d5be388513 FINAL-D-GROUPS.json
7870d6660e56bc501b2926d617605b2ccaf45c036f07a66ad66cd87c9c1ea0a9 FINAL-PROOF-INVENTORY.json
c5dd3200274e96f3cfc0c8308528b05d19d7033cdef7541e2da5e674b886aee6 FINAL-VALIDATION-INVENTORY.json
efd4b111e03de1438f7c579836f14ed398dd5b4b607812e0be64a699da7bd61e FINAL-PROOF-VERIFY.log
d90ecdfb45f5f7a7870525fd1feb1f3adf87ad4d00857af9833929d0e22d24a3 FINAL-VERIFY.log
4fecda09e036aa1ae65f16ffa13426b03926bf1cdf195bd4fc61102a984befee FINAL-PACKAGE/result.json
4082f518766fbc9ca3a3a0a7fa7d370a71853be7eb42e74e0a87343c918cba45 FINAL-D01/result.json
a65edc3d287708b777c3f78af441b5fcba0f20d030dcc18307c500650f50d31f FINAL-D02/result.json
987b8ae4a0f486059a8d179d5e88e60e5bec66d4e8b329e58dc1e932588d1d8b FINAL-D03/result.json
9699145ec23c98dc86f7444844057e0c8b33450f2383e5b846998805520d244d FINAL-D04/result.json
```

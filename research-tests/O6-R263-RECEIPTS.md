# R263 — proof and incremental receipt index (2026-12-15 UTC)

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/r263/`. Base `717df468e54a5221cce81b315727ae9eaf8bc4f9`; source `7ac231439e05998d24dc50f5bf1523cf43a0eb4f`, tree `67abf23458cb8151c4a77865cc8fc1f6bca5ac7e`.

- **Proofs:** 41 serial monitor natives; 31 guarded binds (A11/13, B13/19, C7/9). `FINAL-PROOF-INVENTORY.json` pins every attempted candidate and its native receipt, streams and RSS, with guarded commit and source/TTC pins for passes. First native started 13:31:42.366775; last ended 13:51:43.526663. Peak 10,570,465,280 B. B05-3 recorded an older-heavy-monitor wait before its own start. No signals or locks across lanes.
- **Rejects:** 9 exit 1 and 1 exit 0 with Error (C06-1), all uncredited. A04 direct owner-lemma import; A06 pattern binder shadowing; B04 missing direct CP3 import; B05 reserved binder / missing Metatheory import / wrong Nat equality orientation; B12 missing direct Data.Nat import; B13 private false-discrimination name; C01 explicit dependent lookup indices; C06 missing direct R262 obstruction import. All apart from B05 passed on attempt 2. B05 3/3 reverted, fourth denied; see raw ruling. Compiler rejects are not mathematical refutations. No timeout, RSS stop, dependency rebuild or cache refresh.
- **Separate package:** 207 original seeds, zero `Building`, peak 1,031,028,736 B, 13:52:13.526974–13:52:30.541055.
- **Incremental D:** 31/31 actual changed/reverse-import closure. D01 (13) light with up to 4 pairwise import-independent validators; D02 (18) declared-heavy serial, after D01. D ran 13:52:30.973954–13:53:57.228593. One own `Building`, no Error, exit 0 and fresh TTC per target, target-only date restored by monitor; all source/TTC hashes match guarded proof binds. Peak 10,570,498,048 B; maximum live peak sum 29,754,458,112 B. No FULL, repeated D, forbidden rebuild or migration. The final source-tree gate recorded only the historical 3 untracked paths, production/R205 pins and census `[1,2,0,0,0,1,0]`; no owned compiler candidate.

```text
87337ad41ce44e0e8324d1f698dcdd5d7541364bd3a692583eba2d3683457f34 start.txt
074f668fa7a57e3a8eaf429332e7f7f00c2d699c84da123358c35b03bf1fa220 R262-REVIEW-readback.txt
d6e3536e8f22f94f9d18862fdb8118ef6d82e49f04252ce31322083d91eadae8 B05-exhaustion.txt
f5b5d9778fe95337c6628042136df24424eb98d3b74f3b5118a81a794c2b20bb FINAL-GIT-SOURCE.gate.log
57a11c4572d95c47e7bc993d6b5de40f4bafe098b8f862c0b09073c345653314 FINAL-PROOF-INVENTORY.json
8b1f71768b99f0c3518ab5f25450b4d145734dd50550d7b5288b22ddc02d9b35 FINAL-VALIDATION-INVENTORY.json
2b89a5e9636341b035ec17b31a5b9026c8525b0b0541ebc1fb175cc396c1def5 FINAL-D-PLAN.txt
b32be3776264dfaf3ed091d323c068e188c1a8c52294313b0b20f190e3aa092a FINAL-D01-paths.txt
69d6a46521ba8ba630ad083a644b4fdb441a02e901327baf5cee540f8f26fda1 FINAL-D02-paths.txt
274045d8f1ed7f7d4a6c8418d29167e1768a2feba7c5afcc333de14364611c58 FINAL-PACKAGE/result.json
eeef46d2d8047084becb42de2dc860aa622d915a4d54ec612242fcf292c7030a FINAL-PACKAGE/dgamma/receipt.json
434b188b9c531de7ae9d95f171f85b98ca90c481e92ab271fb021b259432ddb4 FINAL-D01-18/result.json
4492c5e5e01e4b647f86843b74b9812ca548dc24d127773c9d0de1d08199f14d FINAL-D02-48/result.json
1ad79795eb53f77bbc0db1e612c3992811b5a27c80c247b42882cd585390e276 FINAL-INCREMENTAL.verify.log
cfb058f56be05b141d04ab92e8ea41f0d01a0e0c3ca74e7a1e123dd502775efa A04-1/R263ClearMeasuredAt/receipt.json
d7d915f6b2057f5612a1403fa657560f07e8fac6f56a0ff24a636b808abd6452 A06-1/R263RejectClearHit/receipt.json
54c5fc63936e17fc248d8bc24dec3b8df94bd237a7da608bd4b12a924335406b B04-1/R263NativeWordCount/receipt.json
ba50491c4477699b46239bfbb9dc2bdaed3e181e9c5d755f33b0768890fa2c14 B05-1/R263SourcePostWindow/receipt.json
6b452d6cc8e3aec2f3a3b2e17bc8d6709dcca86a837c1440847a4d23d55db9bb B05-2/R263SourcePostWindow/receipt.json
af2a75a87fde279d4c3c7afc8c1338b228d932ec9fb570543b1ba60d492a73b6 B05-3/R263SourcePostWindow/receipt.json
45e277e7f9d7e6beec63ec73eb97a2350d08f7bc6839a8028c7812cc5980b443 B12-1/R263RejectResidueOrigin/receipt.json
6c9fc8e054f9ca96de41a0d21e39b5e6fe863fc04e93b52176b637b7482d6a6f B13-1/R263ClearTargetAfter/receipt.json
e41108801e5bc4e21a072d4cbdaa07280d808583d8ff7cb340986da17be3552e C01-1/R263StepFinalRow/receipt.json
c5eee85f483285e666e2ab9d683f1526b156aff7232b87577469ece0dd3bde48 C06-1/R263DecideReachedRestriction/receipt.json
```

```text
INCREMENTAL OK 31 + package/207 717df468e54a5221cce81b315727ae9eaf8bc4f9 7ac231439e05998d24dc50f5bf1523cf43a0eb4f
```

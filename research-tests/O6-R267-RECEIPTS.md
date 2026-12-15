# R267 — proof and incremental receipt index (2026-12-15 UTC)

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/r267/`. Base `057f0d333fb70a694ff11e7b60820ea799436d4c`; source `980ec7c7665b5ac4a6b99c2e15d44c7fc4b1d963`, tree `561a8fa761afead13216a05838d4c540bd6c091a`.

- **Proofs:** 44 serial monitor natives; 33 guarded bindings in 33 new modules, 1304 lines (A9/26, B12/26, C12/26). `FINAL-PROOF-INVENTORY.json` pins every native/candidate and successful bind, including source/TTC and stream hashes. First start `2026-12-15T16:23:10.870059+00:00`; last end `2026-12-15T16:56:52.036338+00:00`; peak 10,570,350,592 B. Heavy-slot waits are outside native intervals.
- **Eleven uncredited rejects:** A03-1 associativity direction; A07-1 direct cut imports (exit zero but real `Error`); B03-1 dependent dictionary indices; B05-1 projection spelling and B05-2 direct `justInjective` import; B07-1 coeffects import; B08-1/2 implicit constructor row/front; B12-1 dependent tail alias; C04-1 direct `Data.Nat`; C11-1 dependent result import. All passed within budget; no exhausted or parked seam retried. No timeout, RSS stop, dependency rebuild, or cache refresh. Nonbinding verifier calls against absent/failed receipts conferred no credit and launched no native.
- **Seeded package:** 207 immutable seeds, zero `Building`, peak 1,031,012,352 B, `2026-12-15T16:57:44.866885+00:00` – `2026-12-15T16:58:02.746638+00:00`.
- **FINAL-D01-18:** 8/8 PASS, up to four independent light validators, `2026-12-15T16:58:20.600474+00:00` – `2026-12-15T16:58:24.650670+00:00`, max monitor live peak sum 4,531,011,584 B.
- **FINAL-D02-48:** 16/16 PASS, serial declared-heavy validators, `2026-12-15T16:58:35.579475+00:00` – `2026-12-15T16:59:07.640434+00:00`, max monitor live peak sum 10,570,350,592 B.
- **FINAL-D03-18:** 1/1 PASS, up to four independent light validators, `2026-12-15T16:59:14.800048+00:00` – `2026-12-15T16:59:15.655576+00:00`, max monitor live peak sum 1,068,433,408 B.
- **FINAL-D04-48:** 8/8 PASS, serial declared-heavy validators, `2026-12-15T16:59:22.120365+00:00` – `2026-12-15T16:59:50.571793+00:00`, max monitor live peak sum 9,624,092,672 B.

All 33 D targets were exact changed/import-closed dependents with sole own `Building`, no `Error`, exit zero, fresh TTC, restored source mtime, and source/TTC SHAs matching proof binds. No repeat D or FULL. Source gate recorded only the historical three untracked paths, production/R205 pins, census `[1,2,0,0,0,1,0]`, and no compiler candidates.

```text
c2833c5cf7c9b45fdfcf71f07a3300bbb8f4266bcd1e42a103205854ec706240 shift-entry.md
6e6c1d7c14ef5bf39d4a0a110618a1dc0d167898ebe52914ad9f95032277752c R266-P2-ADDENDUM.md
01daf1c031627356d65bdd10171d4167100de98f772468a2dcc4006d3b1be2be FINAL-GIT-SOURCE.gate.log
b96f9afb7385464849c87a144b26d4479574e86c8e7ffa376c7bcdbdd0222ddf FINAL-PROOF-INVENTORY.json
b22334040038cf5c69605bd138f97fe839fa5a9b5d004da9b96f7390fe5c3ecb FINAL-VALIDATION-INVENTORY.json
3d3c0067443cb5bbcc16d0b5b7d16cc0bd9683309c5a48c24aee83223f8dc798 FINAL-D-PLAN.txt
655f110d386f75fff260315832faf9576b1ce4f7715a99dc009fb039ecb60a5c FINAL-PACKAGE/result.json
bf20d7246005453fdfd21b8a51498e225cb7f722de82e673035874761b23a422 FINAL-PACKAGE/dgamma/receipt.json
44e0bbff7d557b00cab2be320e87a93ab58db83f54f4d8037564aa65234b5914 FINAL-D01-18/result.json
546f16771203949221db4518a8cc82c024b84490139e4c738babbfcb482b7a9f FINAL-D01-18-paths.txt
7d35fdcf4d28ac51be257ab924bd3b4c7431aa8dc535502e52238a23afea8ae7 FINAL-D02-48/result.json
8d3e5a2d0d9581ffa66c1609ba0c19d0e7624ab94f0e1cb6c3b64c919bdc787e FINAL-D02-48-paths.txt
83f10dacfec81cb528ea7c8de278966fba5a34d3e52febdaad7755ffa732c96b FINAL-D03-18/result.json
bbe2141cd94dfa724d494b655fc63f49f837f57958742e4152b640e50eeba779 FINAL-D03-18-paths.txt
e269af1dc695207b34bc900656d6a047682e21155d7d113905c5f4a427dbc4fe FINAL-D04-48/result.json
af9ef4223eae9db75a8f3ea1af1fd0b316cf207d7c148225d320618f69c72903 FINAL-D04-48-paths.txt
9cea7e7ddfa3a58b87eb5d9b1e866291e27a182ce48e440dd53af72a8831da5a FINAL-INCREMENTAL.verify.log
```

```text
INCREMENTAL OK 33 + package/207 057f0d333fb70a694ff11e7b60820ea799436d4c 980ec7c7665b5ac4a6b99c2e15d44c7fc4b1d963
```

# R258 — proof and incremental receipt index (2026-12-15 UTC)

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/r258/`. Base `b1c4c3d39d8da56caa4ade0f77efe92cb9b65b1a`; source `d3a77b99fd6c27780031a059f1c23bc0e81be2b4`, tree `4d6d3aafaa094a74502980cf81f9698d5779dbc8`.

- **Proofs:** 44 serial monitor natives, 36 guarded binds (A 10/11, B 11/12, C 15/21), eight rejects. Six exited 1: A02-1 (Coeffects import), B09-1 (pattern shadowed a state index), C05-1 (`OccursHere` import), C06-1 (implicit `lookupFiber` types), C10-1 (typed lambda parser), C14-1 (dependent Boolean pattern partition). Two exited 0 with compiler Error: C08-1 (Coeffects import), C12-1 (direct R240 imports). All eight micros then checked on their own second attempt. No timeout, RSS reject, dependency rebuild, V or exhausted seam retry. `FINAL-PROOF-INVENTORY.json` pins each native receipt including source/TTC (when accepted), stdout/stderr, timing, RSS and the corresponding bind. First start 10:43:41.342880, last end 11:20:13.983614; max proof RSS 11,520,409,600 B.
- **Separate package:** 207 original seeds, zero `Building`, peak 1,031,028,736 B, end 11:21:34.504043.
- **Incremental D:** 36/36 exact changed/transitive-dependent closure. D01 checked 15 light targets using up to four workers restricted to pairwise import-independent targets; D02 checked 21 declared-heavy targets serially. All had one own `Building`, no Error, exit 0 and a fresh TTC; their source/TTC hashes match the proof bindings. D peak 11,520,442,368 B; maximum recorded live peak sum 11,520,442,368 B. Last end 11:24:09.128944. No FULL, repeated D, forbidden rebuild, or signal to another lane. The final source-tree gate reported only the three historical untracked paths, production/R205 pins and census `[1,2,0,0,0,1,0]`, no compiler candidates.

```text
18d45144986562a52a71caac4ed45d9ae4be1f61f8beb946a1c384c3f973638e  entry.md
0fa6542ecea2f930402342b2fbad281cc8c5f545f7b5c73554d0e0b341294af5  FINAL-GIT-SOURCE.gate.log
05758a5ceb67eab854b36f7d8d337b4d56ccbef7409f194502bf0d4a7f420ad0  FINAL-GIT-POST.gate.log
554067544d6c36e6efa8dfcfc68c47f59ae7335a9d136504ce01065d258b41a2  FINAL-PROOF-INVENTORY.json
b7a914f462df171ac3d2ac65a24606b9c9cbd08de1b8c9131b7ee83357a20874  FINAL-STATS.json
4bcf43426b7d55bd74abb6a85a7de6712078950599bde5b34daf3c4e433284f3  FINAL-D-PLAN.txt
1ef350720266d05383261ae46704244c59e0bf4e9be6dd912f32d15cf808d4ef  FINAL-D-BATCHES.json
f8aa0cc792601556b81fc863826d5df0650bf51e93bffccc31fc26600f983cdf  FINAL-VALIDATION-INVENTORY.json
f5dbe41f8a8d84e0e8d83e1d911548febfa4fe3aedc648d64f2a72289d4a4acf  FINAL-PACKAGE/result.json
9a7ff5c42b5545c0569752ee19a592bdc7ab56d54a4def00b0d065f8129fd2b5  FINAL-PACKAGE/dgamma/receipt.json
82e830f8b7d8d662a2a5bb5c62d4d654557d8ef44d379b015cc58384ba5ddbec  FINAL-D01-18/result.json
27cdf1f1b3a56ae66208ba195904c528e501ded47a248f72b639978a0acf541f  FINAL-D02-48/result.json
6adfc4bcaab76ef906173a09ce924ec0a58b55b30d59b4feb0b304099dd7ed25  FINAL-INCREMENTAL.verify.log
192e88e6b4a3295e5c664454ebac78de4695a935a636c54ae8a76fea8049d878  A02-1/R258ClassifyForcedHead/receipt.json
05f0cddfa70abd68f965c4784b75db8df50311765846cec8d49c9ebe844c45e5  B09-1/R258RootStages/receipt.json
5200bce018d36007e2a2b7ca2261804a8d489dc547aa1019f4e8dffb0e010562  C05-1/R258BundleBlockedAtOpening/receipt.json
efb3dcd0c4c505fc8abbf09719958e8144f4ec462fded495d3494e0d47fcc90b  C06-1/R258AlignedRootGuards/receipt.json
1084137fbd1564a4c192f0ed6544bf101ba1965182d6497e15cb65ed6f4ad69e  C08-1/R258LaterRootPlacementBlocked/receipt.json
7a4da2f05929c805a334a736d24e7578fced16a6490d21c335af4e0742024630  C10-1/R258CursorPlacementBlocked/receipt.json
e6f5bf21e76f8715223b356569cf48a6cdee2671806deca21b8113250027e323  C12-1/R258R240CursorPlacementBlocked/receipt.json
2b21ae9f48b657a01b9866a890524678d8e175269eb5fc340cd77fb04e729298  C14-1/R258CutBarrierRefuses/receipt.json
```

```text
INCREMENTAL OK 36 + package/207 b1c4c3d39d8da56caa4ade0f77efe92cb9b65b1a d3a77b99fd6c27780031a059f1c23bc0e81be2b4
```

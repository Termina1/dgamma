# R244 — incremental receipts (2026-12-14 UTC)

Root: `/Users/vyacheslavshebanov/Work/dgamma-raw/r245/`. Base `16179ed1b39d344405755167958c711862dea981`; source `5a4582d4086296c3ce8d5bd5f952c5b05534599e`. `R244-PACKAGE/` first attempt is **rejected**: exit 0 but 37 unexpected production Building lines after relocation, none CP4SupportSolution; no package/D credit, no manual cache or source-date changes. House approved one fresh run after this incidental cache refresh. `R244-PACKAGE-QUIET/` alone supplies the separate seeded package (207 unchanged pairs, zero Building). `R244-D/` alone supplies all 12 changed/import-dependent checks; the monitor used up to four independent jobs, guard 18 GiB, maximum native peak 10,419,568,640 B. Each validation has its own stdout/stderr, RSS samples, exit, fresh TTC and single own Building.

```
b1a7daf88582270afd05350da5b8834a0614b47707916d6494a573a99178d5ac  R244-PACKAGE/dgamma/receipt.json
d1c403f10fdadd79720160f0afc625ae207ec3477af5254bcd245e4afd8e7270  R244-PACKAGE-QUIET/dgamma/receipt.json
b2744b71c4d3c60b9823ccc7b9f9675864f63c048a9f9d07a527bfbefa7e4085  R244-PACKAGE-QUIET/result.json
be5b092802af815025dd36e41c976007a04699d0531dad26fa1decb096492045  R244-D/result.json
261860a9036b6243e8396e625dc3e1382ac2b6bdd26f1f2149934e49569c3050  R244-INCREMENTAL.verify.log
13dfbb127f8b2d4193739eb8990ad9031ef4bfc447e2dc5449969c558adc9f58  R244-GIT.gate.log
PASS package dgamma.ipkg 50895 854441984 d1c403f10fdadd79720160f0afc625ae207ec3477af5254bcd245e4afd8e7270
PASS validation research-tests/DGamma/R244ActualThirdReplay.idr 57590 7176011776 c6d30442e929b43a3abccc94859cfe4fd17578f879047e5912ed28655770b0bb
PASS validation research-tests/DGamma/R244BeginBeforeTerminal.idr 57224 4051910656 23461aca64c37f7f65038e95a2a26589238847b8938ce476adabfaf545c5ea8c
PASS validation research-tests/DGamma/R244BoundaryPairOrigins.idr 57607 4553408512 f1371d83e1b76563c189622099fc6342f2650a133fab648460f04cd0487941b0
PASS validation research-tests/DGamma/R244CanonicalInputConsumer.idr 57226 4570955776 da1b7812b3ee4b996c123c1818972d3bf20d46426f4401f2d2b73ce8420bfef5
PASS validation research-tests/DGamma/R244ReplayAtOwnerBoundary.idr 56968 4229513216 deb9b3e64a4f2c027cad6fddf6efb93e5805879ad24aa1357b78f57c26d9be41
PASS validation research-tests/DGamma/R244TerminalFinite.idr 57245 4114464768 d917837698573aca025807bd6c9cc8d8b609142bac4bba9a1d1582c9351e766f
PASS validation research-tests/DGamma/R244TerminalResolutionObstruction.idr 56969 3090726912 edb00e39bf812e0cda076b87b19946bedbe320067577be9196de92a9eb2fbd50
PASS validation research-tests/DGamma/R244TerminalResolvedGuard.idr 56970 4049797120 0da8dd35f899ee41bc853e7e192e9c5ec150a5b2d6b097bb1617d383214f3311
PASS validation research-tests/DGamma/R244TerminalSwap.idr 56967 3799531520 5471d1e29c4313bbec4a7250f82e221c26ab61e39ee0bcf962a8d748ba868945
PASS validation research-tests/DGamma/R244ThirdCrossingOrigins.idr 57239 4228120576 0de42a662396982b6734ea8f9632b12862d945da26bd78f9b867c16666c6e2df
PASS validation research-tests/DGamma/R244ThirdCursor.idr 59851 10419568640 ac9cd3c059bb93de1e4ad99b5c1f7c8b82e4747ddfc9e630d5cb583724bc9ef8
PASS validation research-tests/DGamma/R244ThirdSuffixWord.idr 57566 4228923392 2da830fd52a98f99fbd2b42978db7a88828d34ff6b4123630d22ebd96eb9a5dc
INCREMENTAL OK 12 + package/207 16179ed1b39d344405755167958c711862dea981 5a4582d4086296c3ce8d5bd5f952c5b05534599e
```

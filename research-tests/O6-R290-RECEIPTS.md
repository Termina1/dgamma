# R290 receipt index

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/r290/` (physical `/Volumes/Anvil/Work/dgamma-raw/r290/`). Source `e65572a28430c00288cfde6500fbce1bf17056ef` / tree `07e033e6168cfc447a4df9808bce5e4baacb393b` over `4ce4ee8df639a0d43b83bdfd38ca50dfdd550282`.

## Proof binds (18 qualified, all current)

Every bound native: own sole Building, exit 0, no Error, fresh TTC, fresh guarded source bind log. All 18 proof source/TTC pins match the corresponding D receipt. Qualified proof window `2026-12-16T08:55:58.583395+00:00` → `2026-12-16T09:22:41.050979+00:00`; max own native-tree RSS 4,602,626,048 B.

| Bind | Proof receipt and SHA-256 |
|---|---|
| `decb120635` | `A02-1/R290FullWidthGivesStrictBody/receipt.json` `1948f68c78d4a1f7252a0fdecc799b35943dbccc6bc71c32a4d147bea2b1ce5a` |
| `fab3b14d71` | `A03-1/R290FullWidthIffStrictBody/receipt.json` `a427e83c15c8c58c46cee43cfa0d1694ef056393b4ccb06d3b3757cce2853a89` |
| `b5f9d11182` | `A04-1/R290StrictOrchestrationBlocksFullWidth/receipt.json` `bc267ba1f657d8087369cbcc04d8b00f15e50f6221d86bf03eeb5eb2d26bca10` |
| `1a6e6f3462` | `B01-1/R290NativeRoleAt/receipt.json` `db61ae4669b70b85ece05dbf0fdade1a86e58efee301cad94c8a9d8d4d2fced4` |
| `d5a4fee429` | `B02-1/R290ReadNativeRole/receipt.json` `41eb73adcde59aebcac134ba886dcfc7829de24f7ae78d784bd68d7c533a8782` |
| `add49075f8` | `B03-3/R290AnalyzeSelectedContact/receipt.json` `c0f48a5162e84f809f40d58f2cf92efa655790c2940c53a2f7dc522a0f52a45f` |
| `6f20264b90` | `C01-3/R290ContactDisposition/receipt.json` `0a741538c6ded226583b3c612894898bd3acfa66a5bf774649434f53776cfe6b` |
| `ffc2806010` | `C02-1/R290LastStrictContact/receipt.json` `4d3acb27706b32187625e57c30010e7dbaf09d4c48a6717c0f06ee3b6efaaa6d` |
| `6db97178b1` | `C03-1/R290ClassifySelectedBoundary/receipt.json` `3b26a1e2c5c36a34a00f47485c7ee2a681ff83734e3f7c3714276844ad0817e3` |
| `3c17ee2ce0` | `C04-1/R290FirstRightNativeRole/receipt.json` `c0fccfa51237e5180754844a587189e3996f4e2d4c9d1d19beb0529371c06a37` |
| `715865a251` | `C05-1/R290MemberPosition/receipt.json` `dd5be3e321af5d5316110ad4f401e6d62b278adc08f247115279ea50a859346d` |
| `d46fb2068f` | `C06-2/R290SplitMemberPosition/receipt.json` `1f599a8462a1fd104b91b9f23e9ee0248f66dbf759be77a6e6909a0ebd25bfd6` |
| `ce4916d3ad` | `C07-1/R290PartitionMemberPosition/receipt.json` `f9e8ed72c1ff99b07606575e356d33ceee851331c3d9c861ea72673b2a76e8ef` |
| `27e62c4967` | `C09-3/R290OriginalRolePosition/receipt.json` `e07c69e1c7dd1cc105de141a496fad54ebb9e32ea4a9acb506b23137222209d0` |
| `4769aa9449` | `C10-2/R290ChooseLastMember/receipt.json` `863df8d57da52af140df754b8659c3996587e83b4d2202c0a38dd48c2c02ae2d` |
| `fffdd77944` | `C11-1/R290ReadMeasuredOrchestration/receipt.json` `d3a26966baa2f6aa72e2b42d5f4a20cb4229f4726cb61f445eb4236978bc63e9` |
| `606546ad78` | `C12-1/R290SweepSelectedBoundary/receipt.json` `361e1e6f41d6ac38b06fc95346a73e12a8942c8f15ad2992a07ad50222090871` |
| `e65572a284` | `C13-1/R290RefineStoppedSweep/receipt.json` `cfcdcce4d2d2a7ca4a06bfd7ea6b71f737fb290154891fcd1a1cdcfe5d8fa647` |

## Incremental validation (18/18) and quiet seeded package

Actual `--since` closure: 18 new targets, zero historical target changes or reverse dependents. Prechecked D-L1 and D-L2 are independent waves (2 and 3 concurrent slots, light guard 18 GiB); D-H is serial/topological at 48 GiB. No dependency rebuild, cache-refresh V, CP4SupportSolution re-elaboration or FULL. D window `2026-12-16T09:24:27.810713+00:00` → `2026-12-16T09:26:23.564512+00:00`; max own D RSS 4,527,063,040 B, max monitor-recorded live-peak sum 4,527,063,040 B.

| D receipt | SHA-256 |
|---|---|
| `D-L1/R290MemberPosition/receipt.json` | `8d0bcb501cfa4f6c4699d062e67b1a41f7b7cb801bb5941ccec568307f5cab50` |
| `D-L2/R290ChooseLastMember/receipt.json` | `ed839c49c150680f037fc0d362ef9f93b646f102b128fb75c1021f9dcfbb575b` |
| `D-L2/R290PartitionMemberPosition/receipt.json` | `29ad44833a67877fa36315390c9295e0d2ff8b6c3b30b820e8ffa319a040730a` |
| `D-L2/R290SplitMemberPosition/receipt.json` | `04fecc7d0a8fea0ba9c92bd3696ca8a5a7776e41de35def0eeb65eab84997384` |
| `D-L1/R290NativeRoleAt/receipt.json` | `1fb432d2f476caf9d65676fb1297b2be0ccd4dd24ff5879c328dea4f49740814` |
| `D-H/R290ReadNativeRole/receipt.json` | `91eb7b825376e4a8f094aae0d7888c69babdb430a76aaa811af5f77a019422d1` |
| `D-H/R290FirstRightNativeRole/receipt.json` | `02fbf4389308631a3cfa7a6a90ebf9fe4d1e1345a354fec3e987f3a4b2453b7a` |
| `D-H/R290OriginalRolePosition/receipt.json` | `3a408f8fd0571abc153f8e7bd1b6b2e9d020c7c1b5700255ba836e9848ff2873` |
| `D-H/R290LastStrictContact/receipt.json` | `f184bfb4b681771351ad3ae8f0b1fab0ff4041616231360bd0b951d55c34c49d` |
| `D-H/R290ReadMeasuredOrchestration/receipt.json` | `65f2fb478d4e15ad27d8b0a205624ce180fc03a8a4cd30962fa04f297065085d` |
| `D-H/R290ClassifySelectedBoundary/receipt.json` | `f7b3c69dde8b411c505fb627bb5a2c076ad0fcd5712d641ab05d852ff36c2ab3` |
| `D-H/R290RefineStoppedSweep/receipt.json` | `cbf58204140cd2374a6f748c8be62896b19326ececb0ce68a78cdf22fbf23142` |
| `D-H/R290ContactDisposition/receipt.json` | `63e8406466f7a6e4a386f01b47502522f9a9d5dd9617fb4f65e4d140baa93299` |
| `D-H/R290FullWidthGivesStrictBody/receipt.json` | `f4cb64b8a88435e54647549fa9d94d70968712645a9cc45b32799c87f0e38712` |
| `D-H/R290StrictOrchestrationBlocksFullWidth/receipt.json` | `de052fe9161444c54e78b05e1484eb7c5d54c9b2fd4e48c508fff389715097e7` |
| `D-H/R290FullWidthIffStrictBody/receipt.json` | `5636ab6c5fd35397029ab4296d06064780d3a71760991df1a5bcf5b90d5198d0` |
| `D-H/R290AnalyzeSelectedContact/receipt.json` | `4c30f3e748307bd5d4342f79ea52c3a7e84900a3afe348e37a82e39ca6e05adb` |
| `D-H/R290SweepSelectedBoundary/receipt.json` | `c8861074ac68599415a0d18b03afb6f9c1b14ab283b3bf79e1241c5abef82615` |

`FINAL-PKG/dgamma/receipt.json` `53ac3485a9037489a61a48a8babc43e0bf81cd9156012f6079b3ac819d9baf8d` — exit 0, quiet, zero Building, 207 seeds; 1,031,028,736 B peak, 17.906872 s.

## Rejected attempts (12, no credit)

| Receipt | Diagnosis | SHA-256 |
|---|---|---|
| `A01-1/R290StrictBodyFromSerial/receipt.json` | successor-add equation orientation | `092146fce5d56b6fcac61f91455e181da482219946dfe4a835c0976c53156da0` |
| `A01-2/R290StrictBodyFromSerial/receipt.json` | missing defining import for transition actor owner | `0be0d84ecc4500c05bcaee2eef9202588f78d55491f7b9357590d00beffb7b05` |
| `A01-3/R290StrictBodyFromSerial/receipt.json` | label/actor-chain direction mismatch; A01 EXHAUSTED (full revert) | `28a036e993f5f6e6f4e3c40d1eafa0ba251f8e17bcfbd9c5a285f7cc28bca5db` |
| `B03-1/R290AnalyzeSelectedContact/receipt.json` | contact family control branch stuck on abstract origin | `49919cecd6260b2f0e10a3982a3f779f8bac448b02007d00489c92dac86f0d31` |
| `B03-2/R290AnalyzeSelectedContact/receipt.json` | internal getCons with nested authentic witness pattern | `def0bb65b41a636c09e327496ac8d04dbe82c0241de980304962ef433d42c2e1` |
| `C01-1/R290ContactDisposition/receipt.json` | birth pattern stuck on projected origin | `fb64c0f6398e66bcda02925e96d000fc57c1c98173f086b9e63c5ac16b2fd41d` |
| `C01-2/R290ContactDisposition/receipt.json` | internal getCons at dependent datatype split | `49ef776048940ab7d88dead6fd8a35a4978ed9fd3e13fda77f81acd2c020d667` |
| `C06-1/R290SplitMemberPosition/receipt.json` | unbound head-transition index in the local scalar proof | `e51621ea73dc5a6a128fabb87155aded8d073a082403303e4189377fe230c14f` |
| `C08-1/R290LocatedMemberPosition/receipt.json` | opaque export-only member readback in Refl; PARKED (full revert) | `11a5aa3040a004deb07618b98c696f92770e382a72b07e144c1414c452c030b3` |
| `C09-1/R290OriginalRolePosition/receipt.json` | unresolved pair-lambda result in the ordinal type | `375cbc8ed6997aaaad1ab81ac90742991df01bd28ad0969649a245210c311994` |
| `C09-2/R290OriginalRolePosition/receipt.json` | missing direct core/bundle cell imports | `4cdf7f379640b7bc4db7a7b74dd39b82d5ad28c942fbb12f2f2f7934d0585b23` |
| `C10-1/R290ChooseLastMember/receipt.json` | terminal proof binder collided with the final-state index | `04d6ccd8ba55c897d40f7cc293e3cf68718df445c64d4982e254428bcb05d42f` |

49 native starts: 30 proof (18 bound, 12 rejected), 18 qualified D and 1 separate seeded package. No source was superseded.

## Verification and review inputs

- `FINAL-VERIFY.log` `ee395f9a75f44efe62dc5edb0dac55dfac5b997c9de69a99c0af252094895e71` — exact incremental verifier.
- `PROOF-REVERIFY.log` `67424467ce656fbf301c38ee60dd1796c45f59efe5a0fe2c6c72716db23fe2cf` — current proof pin reverify.
- `SOURCE-GATE.log` `f9e314cce9e7bdf9a73e99dca26f745e884f895a0ac80ea5747845dc447bed85` — source scope, CP3/freeze/census gate.
- `FINAL-PLAN.txt` `4f6d972a6246b4e5cf251c294a21b48ff8045cba6b02c513f1b4fb87efe2502a` — actual plan.
- `D-GROUPS.md` `4fedf5b1438955bbcd10ea631410fd1907f21ccbd3693d891b78ef948f1633a7` — prechecked waves.
- `REVIEW.diff` `20e922e57cfd569a0e7f70c3900ed29c3fc028fe77ae320f0659b5a941624450` — source-only immutable review range.
- `DECLARATION-AUDIT.md` `a1811fbc6178796e5599980ad9934fd2f610856fa686e2b1403bdd36a111f341` — actual declaration/implicit-resolution audit.
- `TEXTUAL-PROTECTED-IMPORT-PATHS.txt` `b51da29ba23fabc239610905b8684d112deffc2bcee111d8dfd6537887c8d2f7` — inherited textual paths (not TTC extraction).
- `LEXICAL-SCOPE.txt` `f3dc51edaa7abd839b2fdaa5ef85ba41329cbfe49327b6bfad94988d6afa6aa6` — negative lexical inspection (not term audit).
- `AUTHORITY.md` `218a4ab5a7b001e9a1abe5f70da0266a0d85622c236e5165ad5797376d0bd453` — house scope decisions.
- `ENTRY.md` `5017689eeba02a4e2fa56ef4482afb1baac8db569ccba9efe048db826f906f27` — prior verdict and intake.
- `A01-DISPOSITION.md` `444984c7946d9c2172ea9c0189909e4b368759ef0a1075371303cca3c5e35194` — exhausted A01.
- `C08-DISPOSITION.md` `db621ffc6cfa1d79e96fd2b3e799518c7c0ee5e2d4a8f51d9d9e8f99968398ef` — parked C08.

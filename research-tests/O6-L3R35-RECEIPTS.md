# L3R35 — receipt index

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/l3r35/`. Source `867e544783994c134916551f3e147c17a83ae8d0` → `c529af477c7edb53df54147abb35dc046d4de2d4`. All timestamps UTC, 2026-12-15. Proof natives `19:42:36.332221`–`19:47:16.493465`, eight starts, seven guarded binds, one uncredited nonpass. Validation natives `19:47:33.807889`–`19:48:17.033234`.

| Raw artifact | SHA-256 | Scope |
|---|---|---|
| `START.md` | `54d82e7a783bee9a7d8dad8df8de228bfd6f16afd30c7e3191f653b414ddade3` | Prior verdict, verified seal, start/checkpoint/deadline |
| `L3R34-REVIEW-ADDENDUM.md` | `38d54a54bd7e9205c1915211a8eaaac858aa211f0df305bb88cd944b99debca8` | Independent L3R34 adversarial ACCEPT, no P2 |
| `SOURCE-GATE.log` | `07aef1bd635e22e5f1136f10b6d62204bcd4df42d6ad6a6357a75d447d27f99b` | Clean source range, production/R205/census evidence |
| `SOURCE-CLOSURE.json` | `53aa07c867eaad840b5a3deeda079ade61201778cf9f7113f6d9e68ee9165b99` | 147 tracked modules, blob/source hashes and protected identifier scan |
| `TERM-PATH.md` | `e6d659bb38f0b6e3cb4ed4d3ae0e6e1c23d040a0ab9b5799b675d4334f9b0663` | Manual exact term and type readback, both admission and refutation |
| `PROOF-GIT.log` | `93a53293f03b293d8f2a3006b7f5d390068c6a37380f6d3c509f39b17b123e83` | Seven one-declaration guarded source bindings |
| `PROOF-INDEX.json` | `8e7d82756ada41b8b50600494a676851b56a2160be4c2299d1f83281a50e58d6` | All eight proof natives: receipt, source/TTC and stream hashes, timing/status |
| `PROOF-PINS-VERIFIED.log` | `6a1f81a1734f5082c42c511c0fa3c9d0d5d53ff6e38a74526ab12a7f0485fc75` | Seven proof pins current after D validation |
| `D-PLAN.txt` | `6ae824e499b73557bfaf3db18ca9479a0c9daed19d95cc52160f63fd4c81ce08` | Exact incremental changed and reverse-dependency plan: seven |
| `VALIDATION-INDEX.json` | `2cf5721e51442070071e2915784bceedc68ec008d7e5ac3982ceaf071ca52ad0` | All D plus seeded package receipts; CP4SupportSolution seed pair |
| `FINAL-VERIFY.log` | `5e44450d22163b8bb1465947b4add29d8a0faa8953edafacf7228ed760835b8a` | Exact verify.py --since validation of D7/7 plus seeded 207 |

## Selected receipts

| Result | Raw receipt | SHA-256 |
|---|---|---|
| A02 whole generic admission criterion | `a02-1/CP5L3R35OneGeneratedKey/receipt.json` | `568611bd25929a23dcdb5cf5f8c360a489a09fb1fa713a15d91c9f3c940aa350` |
| B02-1 uncredited exit-zero Error; no TTC | `b02-1/CP5L3R35ForkCoordinates/receipt.json` | `b65f0b380b43f77079246f23b36ca728a94b0f5a0d3ff6a8393ce9c587407f57` |
| B02 bilateral actual coordinate exhaustion | `b02-2/CP5L3R35ForkCoordinates/receipt.json` | `b42771b9e9b2f73ed4f52d5880e1bbac55a24bc241d30d70adddc6babd07f33e` |
| B03 both actual raw images | `b03-1/CP5L3R35ForkRawImages/receipt.json` | `2bd285b99ba1983aaa55899d2d114d0ba4588a046fe1f698e4a35efd2884cbf8` |
| B04 exact original fork admission | `b04-1/CP5L3R35ForkAdmission/receipt.json` | `261d444b6ac271617307c01e6f6df1c3cc9540ca306098deb683e1d19af70abf` |
| C01 exact unconditional R19 Fixed refutation | `c01-1/CP5L3R35RejectFixedObligation/receipt.json` | `5d2aca5e1e0f0d8b12128eecb9f43050d1884f82b7588be3ce665b4a971abf8a` |
| D C01 | `D-heavy/CP5L3R35RejectFixedObligation/receipt.json` | `bf04a1b83cac3b300bc29f0be4756e804a85363a5768e6dc95522f3ec80f412b` |
| Separate seeded package/207, zero Building | `PACKAGE/dgamma/receipt.json` | `6e6c24137770883df3e473d9c9c0a73ddf098a79add4a7f0b0d45694ee5f6685` |

C01 source SHA-256 `87a1c93cb0567e5915666b4c69a476d06d2e2145a9c0368eb47ec1631806b58a`, TTC SHA-256 `dda2668131713229252963a27e9bef7318f0a0a93ec0d817dbf24d18e072f9cd`. Largest passing proof peak 1,360,445,440 B (B04), largest D peak 1,501,741,056 B (D B04). Each credited research check had one own `Building`, no `Error`, exit zero and a fresh target TTC. B02-1 had its one own `Building` but an `Error` and was not credited. Quiet package had zero `Building` and all 207 source/TTC seeds. Validation light batch monitor live-peak sum includes terminal `wait4` in the monitor accounting; largest recorded sum was 290,078,720 B. No dependency rebuild or refresh.

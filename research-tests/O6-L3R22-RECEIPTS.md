# L3R22 — receipt index

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/l3r22/`. Times are UTC, 2026-12-15. Source `5628c463ab922f26525b63646a47114e60476201` → `f6b7fc4ff6bdfed1c7bb459792b19ec2f2eafef5`.

Proof native interval `2026-12-15T11:52:20.006607+00:00`–`2026-12-15T12:48:31.076464+00:00`. 98 starts: 66 guarded bindings (A 24, B 18, C 24) and 32 uncredited nonpasses (A 14, B 6, C 12). Peak passing proof 2,558,279,680 B. Largest uncredited terminal peak 49,634,017,280 B (`c20-2`, timeout). Proof natives were serial.

| Raw artifact | SHA-256 | Scope |
|---|---|---|
| `START.txt` | `3e89c17e0accf35ba6d7fc1bdc525452df2d6f14f73a1f0b56a6f01046905f66` | Clean tracking and prior acceptance first record |
| `CLOCKS.txt` | `617e99eaaebcee480543567c43787dcb0186c5d1eee88874ccdf67b2fa6db071` | Start, checkpoint and hard deadline in UTC |
| `SOURCE-GATE.log` | `c173a39e9808377bebfc73bda3ba8f52fb14b83b7d0c8a4cc4343663bc2e29f5` | Clean source range, frozen production / six hashes / three spans / four full declarations and census |
| `SOURCE-CLOSURE.json` | `377038198edbca0c2eb42e98d2d4605bcea9b9e4cd8ea5cae36dbfbf3dc65360` | 211-module textual dependency closure, source and Git-blob pins |
| `PROTECTED-ALIAS-REFERENCES.txt` | `f8850cd2aed2c55b247eae1fc1cb2a75077b27b6587a344a78644bc914ef23ec` | No banned unresolved and deletion identifiers in that closure |
| `PROOF-GIT.log` | `6bf46f96780ab820af5f82bdda7158a3e0c2ab33307efb506e8c0207a5160ff9` | 66 guarded binding footers and commit chain |
| `PROOF-INDEX.json` | `e539c1a9118f5b96ec75f40d4b1b7c67346f657e6675aebe25248a7ba9b04fa2` | All 98 actual proof starts, passes and uncredited failures |
| `PROOF-PINS-VERIFIED.log` | `1a3d771497b24c503c787973bca748f109f51fa2f63789883d5577b034c115a2` | All 66 proof receipts rechecked after validation |
| `A04-EXHAUSTED.md` | `ec292d7f1c984d993a613c457188f458185bd54299a165ace81bbb51866fc69b` | Reverted lookup-put equation seam |
| `B15-EXHAUSTED.md` | `cef7bd9424f6772e0cbfa71390adeb694733ec98173b606496756b3d3dc6d756` | Reverted native pending-depth single-edge seam |
| `C16-EXHAUSTED.md` | `8a09f845befcea3d58a5075f1703da304b727f361d962806ab61325427ad74c8` | Reverted generic two-row lift |
| `C20-PARKED.md` | `74d28dca05b5f2228de57110b45f53ce901a19cc020412c21e097fc099688c49` | Reverted six-cell extraction, parked at 2/3 |
| `VALIDATION-PLAN.txt` | `39cd1f81bfc19b04d793a6d961cebca05781c18d603139506bf4008da2b73331` | Exact changed / reverse-transitive dependent plan |
| `VALIDATION-STAGES-PLAN.json` | `ee208dd238679523a9d2ecf6f21327f6473fbecf9803707c879267c9d47f65a7` | Consecutive guard groups in dependency order |
| `VALIDATION-STAGES.json` | `c958b17fd23025d8fc6b8fb5b99bfdce28ce330d41371f8a7139ebdf5d6d97da` | Dispatch counts, native intervals, memory and output hashes |
| `INCREMENTAL-VERIFIED.log` | `6d08f0926e40c8ada86ca2fe5f6efe0f635004253d3b16fd60c8713c73853f07` | D66/66 plus separate quiet seeded package/207 |

| Validation artifact | SHA-256 | Native interval | Count / guard / individual peak / sampled monitor sum / conservative peak-sum (B) |
|---|---|---|---|
| `package/dgamma/receipt.json` | `4433430417efe59ab96a1f5f336c1faaa60c98a2d5d6919bd0144e4bc8063f33` | 12:49:28.015533–12:49:47.089550 | 207 seeds, zero Building / 18 GiB / 1,029,308,416 / 1,029,308,416 / 1,029,308,416 |
| `d01-18/result.json` | `0ec12508196b6551f6ba4dfc01bf3c33dff0f231f65f2d02fe09b3b05365a303` | 12:49:47.559606–12:49:49.107353 | 12/12 / 18 GiB / 283,508,736 / 900,661,248 / 1,088,241,664 |
| `d02-48/result.json` | `765fb3f363402305cd6cfbad6f57b92e98aa80f5a0a2bbbcd9fc1216055157e3` | 12:49:49.387238–12:49:49.942144 | 1/1 / 48 GiB / 262,995,968 / 262,995,968 / 262,995,968 |
| `d03-18/result.json` | `52ef9aa9d427ba9d94b336f1cf5e733ccf96dcc74c97ed7368d84bca9a03b1a0` | 12:49:50.172438–12:49:52.374685 | 13/13 / 18 GiB / 320,225,280 / 675,905,536 / 1,180,286,976 |
| `d04-48/result.json` | `5695eabeef8fae50b2910e970e82bdf5894daf30284c75be88ddaa505c786e37` | 12:49:52.662210–12:49:53.112903 | 1/1 / 48 GiB / 236,060,672 / 236,060,672 / 236,060,672 |
| `d05-18/result.json` | `9f3137f6fe9b00f168be469cf6615ec58325d6e5cef53bf5a9d16dde8f06d64c` | 12:50:01.573750–12:50:02.822021 | 6/6 / 18 GiB / 299,286,528 / 483,246,080 / 1,116,700,672 |
| `d06-48/result.json` | `b3f22023de8454e6721609260ee5056dc69ba3ddce05806222088c37c138e919` | 12:50:03.109195–12:50:04.213642 | 2/2 / 48 GiB / 304,627,712 / 304,627,712 / 304,627,712 |
| `d07-18/result.json` | `423638fe0278ad8b41b994d38616f33eb5a705833dbda94333a0e2573391c089` | 12:50:04.461825–12:50:05.638298 | 4/4 / 18 GiB / 340,541,440 / 340,541,440 / 1,174,306,816 |
| `d08-48/result.json` | `d70397af6c3a05da238052a56b1ce591da7edf1b978517da7a17c5a433baac59` | 12:50:05.913593–12:50:07.674280 | 3/3 / 48 GiB / 299,466,752 / 299,466,752 / 299,466,752 |
| `d09-18/result.json` | `386d98c625bbb4f9f40cf6ca54e7d76865600e0eed3ce45df04ac66373485abf` | 12:50:07.920738–12:50:09.018190 | 3/3 / 18 GiB / 295,419,904 / 295,419,904 / 578,797,568 |
| `d10-48/result.json` | `dde7b529fcbfa4295301bdd7c444640a2ae7a1e1f8e6b5ddf43e27cfdee41549` | 12:50:09.302247–12:50:10.528598 | 2/2 / 48 GiB / 292,700,160 / 292,700,160 / 292,700,160 |
| `d11-18/result.json` | `ceeb9e25fcf5afb41851d8e178969e0242dbe31f54f6b653c50ff064796c853a` | 12:50:18.568293–12:50:19.708311 | 3/3 / 18 GiB / 303,005,696 / 303,005,696 / 599,556,096 |
| `d12-48/result.json` | `1b6d18b2ec5f6bf5babb3018a90739cf1e9daf701e882e632c502bc3bef4f7a0` | 12:50:19.982786–12:50:27.216812 | 2/2 / 48 GiB / 1,858,240,512 / 1,858,240,512 / 1,858,240,512 |
| `d13-18/result.json` | `70604e5f2132c2d25d698a8b9e821e5cdf2ead2c5243e66e3e51aab6c146c050` | 12:50:27.457346–12:50:34.339333 | 9/9 / 18 GiB / 339,099,648 / 339,099,648 / 600,424,448 |
| `d14-48/result.json` | `e721b26dc0b35199bc74b13efe8eafbd9606133a1589806cd0a0498a4fcdb769` | 12:50:34.631864–12:51:16.797944 | 5/5 / 48 GiB / 2,162,999,296 / 2,162,999,296 / 2,162,999,296 |

Light validations used up to four transitively import-independent jobs; declared-heavy validations were serial. The conservative bound sums terminal peaks of natives with overlapping native intervals. No validation failure or cache-refresh native.

| Selected result | Guarded proof receipt | SHA-256 |
|---|---|---|
| Actual accepted retained cut by membership | `a03-3/CP5L3R22LocateRetainedCut/receipt.json` | `62c59ca01d3b91b3e46581dc30063a9f6113fdeabf0760cde9978661cd84657e` |
| Actual prefix and exact physical live scan | `a10-2/CP5L3R22ReadLivePrefix/receipt.json` | `56495cf405fb280b73ab1de7702b3a936ce05e0f0c86fd818017687deb27a386` |
| Reject same-name reinsert at a live stamped cut | `a12-2/CP5L3R22LiveInsertIsForeign/receipt.json` | `c3130ae0ae4adf6b96ea13167704b2ad164af64c3c192a6c919be52a61ac859c` |
| Inductively recover all marker rows in the prefix | `a21-1/CP5L3R22ScanOpeningRows/receipt.json` | `17d73bbfbd1a7c5badcff7fd62eacbcf71e22ad8b186ad37489928e1d6bd6b51` |
| Any retained event owns a real Begin with same live stamp and clear intervening span | `a23-1/CP5L3R22SurvivingBegin/receipt.json` | `b3cae0ae8e6708bb1ce59adf8abb2394c9a3d39f76462d1466b9091e31e22c7a` |
| Export the exact production located Begin | `a24-1/CP5L3R22LocateMarker/receipt.json` | `52b8e3dc9c639e2fd90ccec0aa35ac8658785f72f9c24d511075df4eb1df7984` |
| Export the exact production located generated birth | `a25-1/CP5L3R22LocateCutBirth/receipt.json` | `bc09e203bca323e355781d880248bec082673d9264fc263a87deb95ca97e906c` |
| Both real chronological membership domains with actual asynchronous matching | `b07-1/CP5L3R22ProjectPairedScan/receipt.json` | `1e762c75cf72cc25a43e72b9a5f926d0fd7641c75350e830aef66488ab75e897` |
| Resolve either retained event and recover both real openings | `b10-1/CP5L3R22ResolveSurvivingMatch/receipt.json` | `42e05d818a714a8e57edd4799ed736aa264b05df3d65a0fa896aa53d6b39791a` |
| Exact mapped parent ancestry and native activation counts | `b13-1/CP5L3R22MatchedAncestryPosition/receipt.json` | `b19bc7e6f3f8cf3fab45b2a4f6312931f3c22499baa55fb502a9ba9b243b7c04` |
| Actual yield at the scanner birth under discipline | `b14-1/CP5L3R22YieldAtRetainedCut/receipt.json` | `54773ace523d1ee764239e9f7e60716dc8308e6019ecb558928c7d706b9387ec` |
| Authentic slot-tag readback from a full suffix witness | `b16-1/CP5L3R22PendingSlotTagWord/receipt.json` | `d9d9e281f6ca260ab8ab4340825b2ba7a4ae24a96b55d8b01ab0de9b3175d6a7` |
| Conditional alignment of tags from equal witnessed slots and declared words | `b17-1/CP5L3R22SamePendingSlotTag/receipt.json` | `5153abcc7fdc2f6bcb217bb5a06dfe6f125bf09cf0c0a5b327cc3880f35bf3f8` |
| Actual parent’s own stamped birth before its real Begin | `b18-1/CP5L3R22ParentBirthBeforeMarker/receipt.json` | `025811b5c8dc2e6fcee4f841b818eb71da665e5bc57c4a65a40dd410e5fe9eb0` |
| Extra catalog premise isolated for tag inference | `b19-1/CP5L3R22TagFromInjectiveCatalog/receipt.json` | `c4cc8ca4110fad05a472d20686f7b6d1913ee836c82e8bde680d93d7665f924f` |
| Whole scanner words on the actual R21 pair | `c03-1/CP5L3R22R21ScanReadback/receipt.json` | `d0b2ff2fcf093c6e4b9c3f2997d9a5aeb2e22c152412c4884b749d7215ad6d12` |
| Exact shifted retained pair from both actual match queries | `c05-1/CP5L3R22R21ExactMatch/receipt.json` | `09c30d66dc113c8af5f12bab1913ff8411b835470ba945d2803d3a48207311f9` |
| Demand to actual matched peer plus independent residence/openings | `c08-2/CP5L3R22R21ResolveDemand/receipt.json` | `f66d73755f4b58cf9582e61a3cb3769ff520afd97b085088d9e5ffccfa95609b` |
| Match cuts exactly the real R21 yield cuts | `c12-2/CP5L3R22R21MatchedSources/receipt.json` | `2f910859b07c2c30ce4e813b136d4072ab5abaa0450d8868a50fbf55cf25f1bb` |
| Actual slots/tags 0/2 on the exact matched pair | `c13-1/CP5L3R22R21MatchedSlots/receipt.json` | `0605261a97ba72b1c5750b06a082570bb8e52b0e0390b9b59ea2abd9646221c3` |
| Pointwise accumulator observation | `c14-1/CP5L3R22UnitVoidAccumulators/receipt.json` | `d3b481c486d886d59ca4b947553ff5ea4cb4235ba174634697332576c606086d` |
| Void-key provider-view observation | `c15-1/CP5L3R22VoidViews/receipt.json` | `01427ee33340ff1bd8ff481011126008b21cc5c91e1ab61820b8607bb5c9412b` |
| Actual original ambient | `c17-2/CP5L3R22R21Ambient/receipt.json` | `208956a3a3784d5ee24338754f8a2c98016d089ccebd6b6a992db33c5db9e150` |
| All-name exact table effects in the Void-key specialization | `c18-2/CP5L3R22VoidRenamedTables/receipt.json` | `aec649a86877dbf3c7b539da0e2341d0f345da830f100088f9500afd1b5fb1e8` |
| Literal unary Active/unretired demanded child cells | `c23-1/CP5L3R22R21DemandedCell/receipt.json` | `6eb39cfd353b2a0a583d187c9f6c690c1f42fdeb28fbc70c9d6bc806d7cbceac` |
| From actual demand to matched stamp, raw image and both exact endpoint cells | `c25-2/CP5L3R22R21MatchedDemandCells/receipt.json` | `14acdf08a527f91a6cdc2d1633328fa13869f32f6c50b5ea189521e7ecc55bb3` |
| Separate demanded-child parent, view and accumulator obligations | `c26-1/CP5L3R22R21DemandedControlClauses/receipt.json` | `ffea3d2c412af91c423ed91ae5c50cb22c58f4800fb2154585b9f0e4fa5c7945` |

Uncredited nonpasses: `a01-1`, `a03-1`, `a03-2`, `a04-1`, `a04-2`, `a04-3`, `a05-1`, `a07-1`, `a10-1`, `a12-1`, `a18-1`, `a18-2`, `a19-1`, `a19-2`, `b02-1`, `b02-2`, `b11-1`, `b15-1`, `b15-2`, `b15-3`, `c01-1`, `c08-1`, `c12-1`, `c16-1`, `c16-2`, `c16-3`, `c17-1`, `c18-1`, `c20-1`, `c20-2`, `c24-1`, `c25-1`.

`c20-1` and `c20-2` each hit the 150 s cap without a flushed Building line; both are actual launched and reaped timed-out natives, not refusals or mathematical refutations. Error-bearing exit-zero starts are also uncredited (`c01-1`, `c12-1`, `c17-1`). Compiler-free launcher typos did not start a native.

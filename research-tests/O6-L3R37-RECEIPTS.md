# L3R37 — receipt index

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/l3r37/`. Source `248ea64281a9bf0a3e4ccc14ad5f374bfa38f594` → `d9361c661bbc26d584134dfd5a25a308240c970e`. All times UTC, 2026-12-15. Proof natives `20:33:19.146645`–`20:58:29.357018`: 55 starts/42 binds/13 uncredited nonpasses. Validation natives `20:59:31.376907`–`21:01:04.483602`: D42/42 and one separate quiet seeded package/207.

| Raw artifact | SHA-256 | Scope |
|---|---|---|
| `START.md` | `97ff832e798d047b392072e796a5b2142f39598c91d780f2928c04d6dd2dd9f5` | Inherited published basis and shift limits |
| `L3R36-REVIEW-ADDENDUM.md` | `bc5100b93069091ee0fe4a36e2e790429e12098344a51dbaeca72f09a69878a4` | Prior independent review; no P2 |
| `SOURCE-GATE.log` | `5eef7bcd91580d4db29c0fa377e822187deb3df7a655d8369a16bb60e7a3f1ae` | Clean source range, frozen hashes/spans, census |
| `SOURCE-IDENTITY.json` | `9830c82835198d8fcd5afc87129b62d296de96a33d4fabdbd589e442b58fe318` | Source identities and exact full-index diff SHA |
| `SOURCE-CLOSURE.json` | `d168c656b7934e7d06dc91175203c097e5070ec02307518b888a5f813aeb252d` | Tracked textual closure, source/blob hashes, protected identifier scan |
| `PROTECTED-TERM-SCAN.json` | `d763eccf7bc2739abbcc2171207bc0352bc8ce8f32234173b01a77bf340a66f2` | Code matches for protected/deletion names including legacy alias |
| `TERM-PATH.md` | `0dc50c79ccb4e8b5d8cb1956bec6fea1fae9b215464dfcd5d04b1c67b2854574` | Manual decisive term and type readback |
| `CANDIDATE-COMPARISON.txt` | `c372e8dad0b677c154ab6ffc66eb10e7ef3ea50af7dfb78af35a39678bb6a321` | Exact CP3 telescope and output comparison |
| `ATTEMPT-NOTES.md` | `0327036abb8bec72659b32a5d60e3cf57272c50c7e2c965516bfd5795f1419d8` | Nonpasses, timing and validation bands |
| `PROOF-GIT.log` | `333ada5d9c66cfcf859e59262e00291ec2556a5d088ddc1573bf6ec49bae97e7` | One declaration per guarded proof bind |
| `PROOF-INDEX.json` | `6fd4fb1048c5045f04832a4954089c0ee1379ba5abb4e95cde4c999d41637898` | All 55 proof native receipts and stream pins |
| `PROOF-PINS-VERIFIED.log` | `eaf03f4614a763133b161ac4713679b4ba441ca56bd7e5cc705ebf82bbe53550` | All 42 original proof pins valid after D |
| `D-PLAN.txt` | `0c2e1b452acb9089ee0cfdd8a163e8d4a1d49f42d8f6c32b00c524101ccbb195` | Exact changed and reverse-dependency plan: 42 |
| `D-ASSIGNMENTS.json` | `9db53fb34ceb42f80ade8cb4d353b043260b9e023c160ca542879db66009698d` | Guard and topological split bound to original proof pins |
| `VALIDATION-INDEX.json` | `2fdda083c7dd2212f8a5b568296d685edc4c0e3539c4e8829ed8e575771a7463` | D42 and quiet package receipts (CP4SupportSolution seed pair included) |
| `FINAL-VERIFY.log` | `73d4066042099741fd55ce70706c59f8633ec46606bf885c3238b105999fe060` | Exact verify.py --since PASS for D42/42 plus seeded package/207 |

## Selected receipts

| Result | Raw receipt | SHA-256 |
|---|---|---|
| A03 bilateral stamped kind and generation fields | `a03-1/CP5L3R37BilateralControls/receipt.json` | `b5060b4bb866e8eeaec15a57d10aac6fc5f05323598a4711a07a4ba97944a3ce` |
| A06 forget ordered A9 | `a06-1/CP5L3R37ForgetA9/receipt.json` | `365d0f9affd0ca309edbce828a809e3f4420f975682b21caca5639a62a5c8adb` |
| A09 bit equality under bilateral reduced control only | `a09-1/CP5L3R37RetirementBitsAligned/receipt.json` | `dc5e5eded901b4519d13660d1903a8e6a1ed129cd86d986b2c1b3887c417788b` |
| A10 actual fork lacks the right retirement on the left | `a10-1/CP5L3R37RejectForkControls/receipt.json` | `bae1f12797302fa98ef42bdb401a94fd0edc55073ae6c959aae6838007b8a812` |
| A11 actual asymmetric pair lacks the right removal on the left | `a11-1/CP5L3R37RejectAsymmetricControls/receipt.json` | `0e580b0308efd496f87bc88540d5ce565a348067f8bfc6f8ddbba379029b79e1` |
| B03 exact bilateral original-birth demand | `b03-2/CP5L3R37BilateralBirths/receipt.json` | `36bc86d491b04485c2d1dbde3aaa67cfd75644c3e5d2e9f8dc5b7989f00f3282` |
| C02 extra-input Type only | `c02-1/CP5L3R37FixedConfluenceObligation/receipt.json` | `17c31590ef8cc5c118496f191103dc3ab19beae5144870fd5dc6dbb9f87dd961` |
| C05 exact R16 crossed negative | `c05-2/CP5L3R37RejectCrossedInput/receipt.json` | `9cfa141c6953114e3e162b6acae5661a544bd53c131cdfb1aaf44214e20e6db8` |
| C06 R29 all-CP3-input negative at fixture dictionaries | `c06-1/CP5L3R37RejectAsymmetricInput/receipt.json` | `0a7b7d5d878f69e15ecb2d879591f07a346f52a1296f4a7163a16e32c7a956b1` |
| C07 R33/R35 exact combined-input negative | `c07-1/CP5L3R37RejectForkInput/receipt.json` | `b47915fa5f87c326e3d546130afd68de551df9910a9748d30d85f40420363c8f` |
| C11 R35 exact births alone pass | `c11-1/CP5L3R37ForkBirthsAdmitted/receipt.json` | `46d8946494b90948252e054f8a1b119ef87e93dd5769824238c596a5ebb3456c` |
| C12 existing R21 combined admission | `c12-1/CP5L3R37RetainedInputAdmitted/receipt.json` | `e30e2e4f6772ff2cbb4720ddc771c1b6ec2959e9048a4549627647b7321efdb8` |
| C14 first timer, uncredited | `c14-1/CP5L3R37CrossedRetirementSelection/receipt.json` | `a0ba4204f0f8bb3e25205b2f066cf0253220246cc211bd53c8202c8fd544c242` |
| C14 second timer, uncredited | `c14-2/CP5L3R37CrossedRetirementSelection/receipt.json` | `90a9a3a25c4747fd7c4aa9b23e4c61aade4c214a4ce6b22e9b9b821acfda3d4b` |
| C17 combined R16 identity admission and full A9 rejection | `c17-1/CP5L3R37CrossedIdentitySeparation/receipt.json` | `dbcbdb2aa16521aab3370eac17cf54931338c40c38d0d284ba4be73d4a277fe2` |
| C21 real forward component/retirement readback | `c21-1/CP5L3R37ForwardNativeQuery/receipt.json` | `e27dbfbe5687ca84afc3afa880607ea8d5ac5389b3544a52bffb12b48419d7eb` |
| C22 real backward component/retirement readback | `c22-1/CP5L3R37BackwardNativeQuery/receipt.json` | `29598bf44b83153ce4ce154df8c7f80a3979c572fa5add55f7e88df8a5cfbccb` |
| C23 full A9 alone at crossed map does not give the new input | `c23-1/CP5L3R37CrossedA9NotEnough/receipt.json` | `cc8f203945aa4a63761a3c91e385c3f0075f1f8fc8778c2054ab0a6d2905f9fd` |
| C24 forget ordered A9 holding the birth conjunct fixed | `c24-1/CP5L3R37ForgetOrderedInput/receipt.json` | `9e45f81e294b2e97bf843f9eb022f33c320f2fee38ee9d6a470134bf2186ebaa` |
| Separate quiet seeded package/207 | `PACKAGE/dgamma/receipt.json` | `1d00ffb3df6528ce07775dc2c1c367a2d11423554946be855ff2c2533cd5e406` |

Largest passing proof peak 2,244,968,448 B (A11); largest passing D peak 2,235,531,264 B (D A11); largest light live-peak sum 1,073,577,984 B. Proof attempts C14-1 and C14-2 timed out and were reaped without a fresh TTC; C14-3 is a distinct body/proof shape within the same three-attempt budget. All credited targets had one own `Building`, no `Error`, exit zero and a fresh TTC. Quiet package preserved all 207 seeds with zero `Building`, including CP4SupportSolution (source `812d874baff27ce025c17ad09527e285079b6ee26a50fec2c4b231723593fda0`, TTC `0572d487cd7d341c091a94b5fa1d6d6685eade50c2b618f38ffc19fca7dce340`). No dependency rebuild or refresh.

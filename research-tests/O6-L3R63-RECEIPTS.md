# L3R63 — native receipt index

Raw root `/Volumes/Anvil/Work/dgamma-raw/l3r63`. Base `4d0f8a1de83c4d2ad373539dcdc1a23c97ac2f19` → source `7848866d8f9dc477696ca1eb5a1a48eddbe5ac8f`; 15 modules, 662 inserts. All native guards 18 GiB.

| Kind | Starts | First start / last end UTC | Peak RSS (B) |
|---|---:|---|---:|
| proof | 19 | 2026-12-16T07:45:27.805869+00:00 / 2026-12-16T07:56:25.893310+00:00 | 375,177,216 |
| validation | 15 | 2026-12-16T07:56:56.037465+00:00 / 2026-12-16T07:57:03.981508+00:00 | 379,731,968 |
| package | 1 | 2026-12-16T07:57:06.020057+00:00 / 2026-12-16T07:57:23.677772+00:00 | 1,029,242,880 |

D15/15 across seven readiness layers, 247 inherited ancestors prechecked. 22 validation overlaps, independently checked against the transitive import graph; maximum 4 live, upper bound on summed per-native peaks 1,190,789,120 B (monitor live peak sum 953,040,896 B). Proof starts serial. Quiet package/207 seed-map SHA-256 `807e0a8df53dd4a9d0e1c0d7b576b59d95da8ddb2ab36da54a252789ae83e337` equals the prior package. Package receipt SHA-256 `61555230bd83fad4b49e924f0c92fad94e351197f4cbe5fb60489f3a13036461`.

| Raw artifact | SHA-256 |
|---|---|
| `ENTRY.md` | `0bde84a32f4b0d1043b56f3e8f1886bd52ca3114dff51121a99328fab9537a78` |
| `SOURCE.full-index.diff` | `15ebb4176e53617e7715bca041bfdcca10994f5038208a24906db71d497beb4a` |
| `SOURCE-HEAD.txt` | `e5f81b347b5b2dfa2295598d7f003e4fc5787c0f8ea8ed4292f0a56dc2275909` |
| `SOURCE-IDENTITY.json` | `35b2e370467ea672ae86ceec1c9f431eed5252f55fafbc70965f006246099caa` |
| `PROOF-INDEX.json` | `f9debf2f53ad27ed075fb75eb924a57ad4bd1cb0ac013dc83833eb7b9b65a22d` |
| `VALIDATION-INDEX.json` | `7d714ce749bc6c22476dee3790486e67a07cd768cc38c7aded8588edc4b6534b` |
| `D-PLAN.txt` | `8d4f50df7c73a4a535c8dd9d432d28c960b3fb650025433261e9fe43e424aade` |
| `D-PRECHECK.json` | `f1c4cc2d8d8aa5e771d099b2012db43aac65b2a4b84a884b8e023aa6383f3cc2` |
| `D-OVERLAPS.json` | `59577484833822b6c212b55b9ad12e75e58efd4df7d57f5df7721ab93a116c65` |
| `COUNTS.json` | `15288214ebed01811e31a682fb2be270811cf58632dae046387f2f365ae35a05` |
| `SUPPORT-PRECHECK.txt` | `2c0fbc9bfe2a0ffffb6338eab25d7b422db8c01ffb275a31f598535735409440` |
| `TERM-PATH.md` | `1ae5c080f5e6497d19f3c3f37aba16c135a8081325ca6a64d21b340eefb6ede1` |
| `P2-R62-ADDENDUM.md` | `627c57432de719052f6318446af91fbce030b40cdbea0fb06957a888fc6363e5` |
| `RESIDUAL.md` | `2eb1dcf7b28c4233e0ec27882ed5d7cfdae37090aabea24b36ed31cdcbe1f322` |
| `FINAL-VERIFY.log` | `1f022c59ebad134df121de452b44536633939432618796ab205e74122a339932` |
| `PROOF-PINS-VERIFIED.log` | `daf177c9e6e51fc91992d2127be9ac509cc1ea020a65f21d0e4a9f368b30caaa` |
| `FINAL-QUIET-GATE.log` | `131eb79c2fdccfec663133b45bf6a8408d73ff27ebaa025c8979f2e44a0c2264` |

| Unit | Target | Proof receipt SHA-256 |
|---|---|---|
| `a01-1` | `CP5L3R63AdvanceSource` | `e3ba571b09cfe3fea2167c8292ef51debfc58b8daa39f76a831163e5633f8f13` |
| `a02-2` | `CP5L3R63MatchedAtSplit` | `00c519fbb8ff39852be26af77e377461f211a289ad7dec55f56ab520e8f83cc0` |
| `a03-2` | `CP5L3R63LandingAtSplit` | `2dfcb58f965b43d5b4754e280cfc1ca2e41adbe84ec19c9756289169a2037aa1` |
| `a04-1` | `CP5L3R63AdvanceEmptyInventory` | `01939ef27e558da512d0717d7205256cd0aca3cbb539ebe7428e19c652f41b1c` |
| `a05-1` | `CP5L3R63AdvanceNonemptyInventory` | `d099b7bcb9bba9964575897cb9d2599b370fe32bda415cadc80b604ea289e3f8` |
| `a06-1` | `CP5L3R63AdvanceInventory` | `fe7b213033ab2b6d3286616144804596841e233699e55bd4687a9f7a2bab014c` |
| `b01-2` | `CP5L3R63StepInventory` | `59969adeab72f5315bdd266b65237b18b1ddaab59d8242e7e44d660c14f3b2fd` |
| `c01-2` | `CP5L3R63OriginalInventory` | `47d4ba5fe11ef534e0aea8a835b2942957667be25115e4ef499947f9c23debdd` |
| `c02-1` | `CP5L3R63OriginalRetainedRun` | `ef9aec8b530e4bed0acf94656c269e0154b6c294e5aec60a7bdbe9e7ce68119f` |
| `c03-1` | `CP5L3R63PartitionOwnMember` | `38030a7ba3bc2c803bb4408501eef641d2db23cf0ed4e041ea5ce720f4389440` |
| `c04-1` | `CP5L3R63QuietSelected` | `3d57602a584a591da591ba56f10f00b88e6a8b89635afccd6151760c6b89f5c8` |
| `c05-1` | `CP5L3R63CapturedMember` | `41293b5204fcaedbc0fd96c5c7dd679a3387a52ef364625d1616f97264309119` |
| `c06-1` | `CP5L3R63QuietLetterAt` | `d5e77c118b04fe374615bbe8c4f852ea5826cce4f9920bc7aaf76014e64227da` |
| `c07-1` | `CP5L3R63ReadQuietLetter` | `1dc315e3260210f252dfa6071bc342faaab9fda7df15dce939b89c378aa5da3c` |
| `c08-1` | `CP5L3R63QuietOriginalRun` | `3d34239ecb4fc20ae37ae4fc863fbcbabf6586890e08f2e30e4ce82b795f0efc` |

All four rejected starts retained, no credit: A02-1 indexed Fired before/after inference; A03-1 distinct checked-proof projections do not reduce to the same term; B01-1 nested `Refl` tuple coverage; C01-1 reserved identifier. Each passed on its second attempt without a companion or change of intended target. No exhausted units.

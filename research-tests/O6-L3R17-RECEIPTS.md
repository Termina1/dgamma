# L3R17 — receipt index

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/l3r17/`. All intervals UTC (2026-12-15). Source interval `1a9a386800f2031bc2b97fcc14aca375338d6353` → `df747cd06efb255d789343fb638936ade0be8fbe`. Passing receipts pin source, TTC (or seed set), attributed stdout/stderr, exit and peak. Nonpasses remain in their original directories, without credit. Monitor logs retain any waits for declared-heavy natives; no other lane process was controlled.

| Raw path | SHA-256 | Scope |
|---|---|---|
| `prior-acceptance.md` | `be09c70a68e84a7131cd7e8c90a0edd8c5152ec4c6eaeb6ee9f4c1778d298c27` | Inherited published L3R16 verdict and seal (recorded first) |
| `shift-times.md` | `cb54c207523651fb6a2bece9e3706b6237bab3699bab75681cb1219e564ea7b4` | Entry, checkpoint, deadline |
| `L3R16-REVIEW-ADDENDUM.md` | `b5b53d0d857e6a33a3a353c295b3e7a8f26de7d0d32b30274d4ee486a6203656` | Both prior reviewer P2s paid additively |
| `SOURCE-GATE.log` | `04a7c2df04a31f5916502480b41325992ed4042e9576c5520fffb5790c3fe767` | Clean source HEAD and frozen production/census |
| `SOURCE-CLOSURE.json` | `bae5c5544538da7a72fac1c9f50d1aa570009ba234037986c3485a16130c0b49` | Static import scan (156 modules including 41 new) |
| `PROOF-INDEX.json` | `97e3f209c462686ddcb251b88969b3167216a1c1ac5862adf255b37bd7514bd6` | 55 native proof attempts, 41 binds, 14 nonpasses, individual receipt pins |
| `PROOF-GIT.log` | `f318275181abac3173968e99b7d46c13947fcc39b036d70b2ca4af92bf31179f` | Exact ordered commit/parent chain and guard footers |
| `PROOF-PINS-VERIFIED.log` | `2137bebd593476dea31d5c7e945340ea12fa768db30a63692bb62819903d2719` | 41 guarded proof pins still current after D |
| `VALIDATION-PLAN.txt` | `38af423a60cf5ba32414a87995d63c5ac78e493771b9c0fa9dc4172806ae5f65` | Exact changed/new plus reverse-transitive dependent closure |
| `VALIDATION-STAGES-PLAN.json` | `fe3d2a472ccdbbd3c3a23f83c9523846467b784a09fbaecd54ec767c89678ddb` | Validation commands and guards |
| `VALIDATION-STAGES.json` | `b4dae8b1f572f32e669971bcb3862b8e8716ed8601fa2b78e1cb8d2efc6cb78a` | Native endpoints and receipt SHA-256 for all validation runs |
| `INCREMENTAL-VERIFIED.log` | `9a57d0bfe859d39958787cbf6539117962955e39fd556f587bcdc41b3c945b5c` | D41/41 plus quiet seeded package/207 |

| Validation artifact | SHA-256 | Native interval | Count / guard / max peak / max live-peak sum |
|---|---|---|---|
| `package/dgamma/receipt.json` | `631d3ca25652540cd1cb5df09e1e9787ac2f6a6a2bbea6c9b1c73cf2d4db34fb` | 07:18:11.659094–07:18:29.750064 | 207 quiet seeds, zero Building / 18 GiB / 1,029,292,032 B / 1,029,292,032 B |
| `d-light/result.json` | `d6e859b1cda82fb98e6bc43c024aabdca99558047e3003dd5284add149d77a75` | 07:18:30.155716–07:18:34.154137 | 23/23 / 18 GiB / 312,573,952 B / 727,777,280 B |
| `d-heavy/result.json` | `c5a106ae673a42a9f0613b661bf34d16b2867a7959fb6910bb9b6190822c3736` | 07:18:40.682895–07:18:54.099436 | 18/18 / 48 GiB / 444,186,624 B / 444,186,624 B |

| Selected declaration | Guarded proof receipt | SHA-256 |
|---|---|---|
| Actual native cursor occurrence and split | `a03-1/CP5L3R17LocateCursorHead/receipt.json` | `a4a8b250dd0a23e947fd9f28d269e6092d0ea1e715eb2121f7eaeff985d5d9a8` |
| Actual Child1 birth packet | `a07-1/CP5L3R17ChildOneBirth/receipt.json` | `854e530678da2b7978d3b2054985612484d6f00ebb67bccd281572c054f1ea79` |
| Actual Child2 birth packet | `a09-1/CP5L3R17ChildTwoBirth/receipt.json` | `a589b448a7d2167f4a8b7d4705b9876cfe9ede1c1f025400e9c449a0390953dd` |
| Actual Child3 birth packet | `a11-1/CP5L3R17ChildThreeBirth/receipt.json` | `41548c3fd0791770459b0d52360e781d0e5e64d0f1ee36cdeaa63bf1e8285024` |
| Actual root external anchor | `a13-1/CP5L3R17CrossedExternalRoot/receipt.json` | `5761b040d5cc8b64f3de693f305c98968ed5a1e7f8d4f773c7ec80cfc4fe6161` |
| Slot uniqueness for one pending suffix | `a16-2/CP5L3R17PendingSlotUnique/receipt.json` | `9436015a56ff519107677d510c128e505075d1a961ec9ffbbf71ec428587c495` |
| Positive 1@2 ↔ 1@2 structural alignment | `b06-1/CP5L3R17CrossedChildOneAligned/receipt.json` | `4d1754239f893a88b1e15476d3f0f500012bb1924a500a8f6fe67902b070bb37` |
| Two-hop 3@8 structural alignment | `b07-1/CP5L3R17CrossedChildThreeAligned/receipt.json` | `b4415d25b823c66a7c23942f03d314a7e735c3a0b7f4f390900cb0fb12e9f752` |
| Actual distinct slots and tags at 1@2 ↔ 2@4 | `b08-1/CP5L3R17CrossedSiblingMismatch/receipt.json` | `39add39b0ad73ba3f4395f27825a6e96cdca96151ee5f0d0243b5fa8d5104aa6` |
| Depth bounded by both physical ordinals | `b09-1/CP5L3R17AlignedBirthDepth/receipt.json` | `ce72bfc423800418b9c6c3375bccaff38ba598e226862530a5d67cd613cd24d3` |
| Per-edge persistence frame | `c01-1/CP5L3R17SameResidentStep/receipt.json` | `1818008cd57bdd09be04b69c753909094f933b80d5fa08068e844f6fbb032bde` |
| Actual lookup scan stops on absence | `c04-1/CP5L3R17ReadLiveTail/receipt.json` | `445dfdc4743174d0387d7f2d19a54157ba017282da08d3be41ed3e35ff69ac1a` |
| Frame tied to the exact generated birth | `c07-1/CP5L3R17FrameGeneratedBirth/receipt.json` | `038edd7e671f211ded6e9ef458f8ceb683910e50714b459eeff998b7424e227d` |
| Framed actual Child1 lookups | `c10-1/CP5L3R17CrossedChildOneFramed/receipt.json` | `7eb1cd0937e7c5de448dec5d6d3d08a5ab1e924e7e092ad4a63b49f0860028e1` |
| Childful ordinary control at identity | `c16-3/CP5L3R17CrossedChildfulControl/receipt.json` | `4f89bc2a1025efa96e590bb45038ae2821014b113a6e5d34359f6dc013187956` |
| Native scan retains 1@2 on the same suffix | `c18-1/CP5L3R17ChildOneStampedSuffix/receipt.json` | `7e4f9e14f3ce4ef2691c209c192470d1be1ffe164e33d8922b4cd661d37c7306` |

Exhaustion boundaries (no credit): `a15-1`–`a15-3` and `c06-1`–`c06-3` in `PROOF-INDEX.json`. No cache-refresh native was needed.

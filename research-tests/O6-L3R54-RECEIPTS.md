# L3R54 — receipt index

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/l3r54/`. Base `9562b9fc90a7e05a10f5357816493ce4065f78c1` → source `7afd578e4defe9be3c6d2af813cecd0b7dc71446`; exact full-index diff SHA-256 `a36853a1a76e279160464cd6549ead48866f0755bb8db3098bd130397e61d436`.

Proof 2026-12-16T03:38:36.066800+00:00–2026-12-16T03:49:13.463137+00:00; D 2026-12-16T03:49:46.934151+00:00–2026-12-16T03:49:53.872128+00:00; separate package 2026-12-16T03:49:54.236297+00:00–2026-12-16T03:50:11.788857+00:00. All guard 18 GiB. Proof peak 324,255,744 B; D peak 324,354,048 B, max monitor sampled live peak sum 720,715,776 B, conservative summed per-native peaks for actual live sets ≤1,193,443,328 B (27 independent overlaps, max 4 live); package peak 1,029,308,416 B.

| Raw artifact | SHA-256 | Scope |
|---|---|---|
| `ENTRY.md` | `d0c7a1f57f56380d225859a626726a55a0b6fe77338ab9a32467c47d1dcc8e80` | Previous verdict, start/checkpoint and A02 disposition |
| `SOURCE.full-index.diff` | `a36853a1a76e279160464cd6549ead48866f0755bb8db3098bd130397e61d436` | Exact source-only Git diff |
| `SOURCE-IDENTITY.json` | `e8623b0980397851affa31340d79c981565c0e39703ad5196cb6f7505a9977fa` | Source SHA/blob/commit pins |
| `SOURCE-CLOSURE.json` | `95409b1061d8d572b6ebe58e5be7459910c5308cedb8893ab305794e2283bc2c` | 97 Git-pinned transitive sources of new targets |
| `INITIAL-TERM-CLOSURE.json` | `e22d82da69f0f39db4d2bc783671dd201ee27382dba0825ecd207a54a551bad4` | 35 seeded sources on the new CP4 recovery/foreign-effect path |
| `C-TERM-CLOSURE.json` | `f7c285454b234947bdaa6f87e92c24bbe6394cb78652e30bded0bd995a5d632d` | 373 seeded sources for native R48/R53 interface readback |
| `TERM-PATH.md` | `42b99ad9136c7ee7edd19149e7058defe6243be87d184ccb7625f197d4198f70` | Source-level term provenance and scope |
| `RESIDUAL.md` | `674c96c4f656acaf2a4186dc2a6b845746f364d274ded5d5ea124c5426aaff29` | Exact open obligations and next step |
| `D-PLAN.txt` | `bc6e2b4bc10725d71eedc282c2f08c186216db5bd0e98f6662ca0c100198c73a` | Exact changed + transitive-dependent closure |
| `D-PRECHECK.json` | `a73f94d6a91de594063cd83622c3079207816144f5e93c865405128f09b7cd56` | Initial target/group/disk and seeded predecessor preflight |
| `D-OVERLAPS.json` | `4464f99789c90ac0886758a981265b9d8d5c5f430b3643dc9c909ca3942eb1e4` | Actual pairwise-import-independent validation overlaps |
| `PROOF-INDEX.json` | `bf247f72c1be1edd9d5b4af422246334585886f4f55f1a74201d9a7955861fdd` | All 23 proof receipt references and 18 source bindings |
| `VALIDATION-INDEX.json` | `7db1daaac966768af64560b1ca9e968e8d80227ac7fc72056a8b9565f7189780` | All D18 and separate seeded package receipts |
| `COUNTS.json` | `e4169245d1203e414f6f19b8941faa0a826a4d85f3212d09384f8e5d75c826fd` | Time/RSS and qualification counts |
| `FINAL-SOURCE-GATE.log` | `a513fe4faac1effa71e6a55e7550d95d87383f224d7b1dd3fb8ff10c5766cba7` | Clean source, unchanged production/freeze/census |
| `FINAL-VERIFY.log` | `61465201863becb2c428f8261d7cbee9a21f176169d792f63778a92590f04b94` | verify.py --since confirmation |
| `PROOF-PINS-VERIFIED.log` | `d4d77096efd50d2cef933d28f2b861731139a3c90dedfa7b6e0110e05b33343d` | All 18 proof source/TTC pins reverified after D |

| Unit | Target | Guarded receipt | SHA-256 |
|---|---|---|---|
| `a01-1` | `CP5L3R54ReplayOwnEntries` | `a01-1/CP5L3R54ReplayOwnEntries/receipt.json` | `7d7e5622a1892a8ce09a9fb82043d119d0bfc10734556337e36c5ce2402db72f` |
| `a03-1` | `CP5L3R54ClosedOwnEntries` | `a03-1/CP5L3R54ClosedOwnEntries/receipt.json` | `3d037b32ae921ab64705c7a5bf98fb72a70af0e69f1e0fd47323f2471d0da60a` |
| `a04-1` | `CP5L3R54BeginOwnEntries` | `a04-1/CP5L3R54BeginOwnEntries/receipt.json` | `5e9e1a0012c6dc1f66bc8e12b7a31ec036c19477a9c9429b0d1297ba973c4e31` |
| `a05-1` | `CP5L3R54OriginalClosedRestore` | `a05-1/CP5L3R54OriginalClosedRestore/receipt.json` | `3c4536df0168702c59f3a5ef3fd075e2c82f3faab2fed47a96a1ecaaa23ab4d3` |
| `b01-1` | `CP5L3R54ForeignOwnEntries` | `b01-1/CP5L3R54ForeignOwnEntries/receipt.json` | `3e7ffe05934bbad9011cdacdee4eac25690f6bc696c663e2351acfd32bbfc0af` |
| `b02-1` | `CP5L3R54InactiveOwnerStep` | `b02-1/CP5L3R54InactiveOwnerStep/receipt.json` | `9edf924bb6611f3b0be747615106eb98f5396ad245106eb2637f51180bf385a1` |
| `b03-1` | `CP5L3R54SeedTrack` | `b03-1/CP5L3R54SeedTrack/receipt.json` | `4da38a9da24996ba7de7a07b7cb7117b3e4a259e0a67f9183224115d623d0491` |
| `b04-1` | `CP5L3R54AppendHopEmbedding` | `b04-1/CP5L3R54AppendHopEmbedding/receipt.json` | `929a83d8b404518b6e464634e4ef250a238f93a280297715686dbd2579afce41` |
| `b05-3` | `CP5L3R54TrackInstalledHop` | `b05-3/CP5L3R54TrackInstalledHop/receipt.json` | `7c50a420d6b572e9a4920469fbeceff7c263252efc0001037f6ab35808300c33` |
| `b06-1` | `CP5L3R54TrackCheckedClose` | `b06-1/CP5L3R54TrackCheckedClose/receipt.json` | `0bf1465a36d3ce1c44fd68fdbfbac3e01be64d9ddbaa54dd35161389bd244bd5` |
| `b07-1` | `CP5L3R54TrackInactiveHop` | `b07-1/CP5L3R54TrackInactiveHop/receipt.json` | `717730054146870122542e9f9b21f3db3c783f84be972578fe3012de679e6e29` |
| `b08-2` | `CP5L3R54TrackCheckedOpen` | `b08-2/CP5L3R54TrackCheckedOpen/receipt.json` | `f618c4d9f9a65d2f55091fa7bb70903ad46a0d4d3b9be592c1674cb2287a1904` |
| `b09-1` | `CP5L3R54TrackOriginal` | `b09-1/CP5L3R54TrackOriginal/receipt.json` | `659fbcbad6e48247b77a46bd2c11c604feca59fc5fe048305ef8e0e51bfbbb36` |
| `b10-1` | `CP5L3R54InactiveEntriesFromEmpty` | `b10-1/CP5L3R54InactiveEntriesFromEmpty/receipt.json` | `bb5a9c807431d7b6f8ce9344d1271b6165235b344d8ff0a073780182bbe7947e` |
| `c01-1` | `CP5L3R54LastOpeningOwnEntries` | `c01-1/CP5L3R54LastOpeningOwnEntries/receipt.json` | `10ebfde4e73f9b922ba4e206e2f86ec6192c2204268b328c9d7f4823d3621bda` |
| `c02-1` | `CP5L3R54NativeSeedEmpty` | `c02-1/CP5L3R54NativeSeedEmpty/receipt.json` | `c357bc4a5762fee076208bcff6949de37a74de60a59681dfc4e9bf3cf0f0634f` |
| `c03-1` | `CP5L3R54OriginalPairSeeds` | `c03-1/CP5L3R54OriginalPairSeeds/receipt.json` | `af0951f33845c7ed5094c25e7d1057550fcbd71d8345217179a4842906d7c172` |
| `c04-1` | `CP5L3R54LowerLocalInputs` | `c04-1/CP5L3R54LowerLocalInputs/receipt.json` | `c33ed2166d996e3e80b48847cbea2212648cb565e8d0718dec1745d52ae83a32` |
| Package | `dgamma` | `PACKAGE/dgamma/receipt.json` | `fe9ddbaed0a4697ede7611140cd20b7395c96cc45f84009e1fc7b8c3e70c9fbe` |

Uncredited: A02-1 arbitrary Context equality dependent LHS; A02-2 distinct uniqueness certificates in conversion (A02 reverted; no refutation); B05-1 explicit cursor index; B05-2 missing direct defining import of `OccurrenceEmbedding`; B08-1 missing direct defining import of `bindings`. No dependency rebuild or refresh. Each PASS built its own target only; the package had zero `Building`, empty output, and exactly the same 207 seed pins as L3R53. No FULL.

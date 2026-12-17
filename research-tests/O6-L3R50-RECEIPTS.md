# L3R50 — receipt index

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/l3r50/`. Base `99925d96151d71049f535b6f904259ccb895c965` → source `92871425646aa33ef68f7332ae25ec81e51c15fb`; source-only full-index diff SHA-256 `03fe1985c4a7fff54056f71c5d60dece72a00eec027ac4912bb343722c571633`.

Proof natives 2026-12-16T01:48:49.553352+00:00–2026-12-16T01:58:37.804251+00:00 (17 starts, 13 binds). D13/13 2026-12-16T01:59:22.893085+00:00–2026-12-16T01:59:27.259169+00:00 (19 import-independent pair overlaps, max 4 live). Separate quiet package/207 2026-12-16T01:59:37.243816+00:00–2026-12-16T01:59:54.186664+00:00. Peak proof RSS 378,732,544 B; D peak 378,978,304 B, monitor aggregate live peak sum 588,218,368 B; package peak 1,029,275,648 B.

| Raw artifact | SHA-256 | Scope |
|---|---|---|
| `OPEN.md` | `b8d4dee293f0bc653ab0ddc7c5c311fa4dbaa081606283936448a407c275f03e` | Prior SPOT verdict, publication readback, and times |
| `SOURCE-IDENTITY.json` | `7514c05aa519a0ece0cacfc16d35540a6d87e795df87e23c6d3372e4ae824240` | Exact new source files, content pins, Git range and tree |
| `SOURCE.full-index.diff` | `03fe1985c4a7fff54056f71c5d60dece72a00eec027ac4912bb343722c571633` | Full byte-exact source-only diff |
| `SOURCE-CLOSURE.json` | `a6d791c7c046a27924c8bc720f5062933bc2a5592ea1111672c3bc2efe3680a4` | 113 Git-verified project source blobs; reachability and protected-term scan |
| `TERM-PATH.md` | `69ed599ef42ccb47359c46b4c6c3b00cce5db48901f2320013044a794e9f1eb4` | Source readback for all 13 declarations and proof dependencies |
| `NEXT-ANCHOR-LEAD.md` | `d502edd669073707ccf90462f69ea0a73027c76980783f352700d49cd628a5e5` | Remaining path/anchor producer with paper and route boundaries |
| `A-SEEDED.txt` | `24ba72bbdf9f226c304cc5fb7cfabcc535800fc73f7a591fec16228e8c06057f` | Seed check before directly importing transitivity |
| `B-SEEDED.txt` | `59c889b638f666ca12f1fe40145153a486a988d55890ccf7e53c9ab2c1f1a65c` | Seed check before directly importing local projection |
| `C-SEEDED.txt` | `825a1a651f7c09255f205350db25f9bacf5d0e3a34c74b9f1bc1a88856a7e30d` | Seed and availability before importing R48/R49 consumers |
| `PROOF-INDEX.json` | `7db2c6a68ac11a9fd4102b9532db68a1c2d75720aa3cc59120000544d9463a3d` | All 17 proof receipts; 13 guarded bind logs and 4 retained diagnostics |
| `D-PLAN.txt` | `dfab415b184545b1a0f8c2d3ff2d8a71e3ffeb3d59708df94cb46e0bcfe07aaa` | Entire changed and transitive-dependent closure since the accepted base |
| `D-PRECHECK.json` | `280a8ab7f2fcfc173be98e427711fba229a74d9bd8f45833419c02ae116a9eb4` | Light guard, predecessor availability and planned import-independence precheck |
| `D-OVERLAPS.json` | `67c00bd6e2ca398c6691a514bf08eb43f7f40b58ccae821bbcf9a7544cfbeac5` | Measured import-independent overlap pairs and maximum live count |
| `VALIDATION-INDEX.json` | `78eb679eaf8c0c4a2d41ff810c585eaff3e9008a9dcb58450cd91d313b7f47a2` | 13 D receipts plus separate quiet package/207 |
| `COUNTS.json` | `4ec6408c9eafdeba7cd6bb777ca45d50c7f7278b6dc827c2e80b0d1b8d5f3a98` | Proof, validation and package counts, timestamps and peaks |
| `FINAL-SOURCE-GATE.log` | `1be5b53626095f8a3441c22c51542126ec9e00f2aae31e9577480e0f7dba3a80` | Clean lane and unchanged production, freeze and census |
| `FINAL-VERIFY.log` | `66f0c9a64119a1603ab5a7bcc7dc96335da15beb9292158bbc4cef5d7ba13816` | Successful receipt verification of D and package using the exact base |
| `PROOF-PINS-VERIFIED.log` | `f0a88a52f7586a6f74651071387a1ed9fbadf582f3692810d6f4f65267d7fb7f` | All 13 proof source/TTC pins reverified after D |

| Module/check | Credited proof receipt | SHA-256 |
|---|---|---|
| `CP5L3R50ForeignPath` | `a01-3/CP5L3R50ForeignPath/receipt.json` | `e5005b41b6b5262e21789d37d2803e7210c41f05e9202696b31fcee75ca5eb3b` |
| `CP5L3R50StableAtJust` | `a02-3/CP5L3R50StableAtJust/receipt.json` | `d0de9001e27b3b4ec1e654af6b9ac53b8fc6966d651d257feb914ceab462df11` |
| `CP5L3R50PathOutcomeAgreement` | `a03-1/CP5L3R50PathOutcomeAgreement/receipt.json` | `a124cc82a9af3244b828bcac1603a3382bc533a2a6d93c42de4755246c623890` |
| `CP5L3R50AnchorLocalInput` | `b01-1/CP5L3R50AnchorLocalInput/receipt.json` | `823938eecd3cc4b26c1dc1e5c31f9ff0670d831d3eb14f505c77fb366e4cb09c` |
| `CP5L3R50AnchorStepAgreement` | `b02-1/CP5L3R50AnchorStepAgreement/receipt.json` | `eca6f62ec0048a3be6d58f22a1df4f4ee4441093bf3b1f0238992c8fce61fb76` |
| `CP5L3R50AnchorOutcome` | `b03-1/CP5L3R50AnchorOutcome/receipt.json` | `53d11b23dc3680c40fb07aad8fe59358ff405760d0d089bceaa8d38d6fddb670` |
| `CP5L3R50AnchorOutcomeReadback` | `b04-1/CP5L3R50AnchorOutcomeReadback/receipt.json` | `d72ae179add58c8963925c944c7ab0b35db3e2e357cd44a68bcacd5a982615a8` |
| `CP5L3R50ProjectSharedAnchorUndo` | `b05-1/CP5L3R50ProjectSharedAnchorUndo/receipt.json` | `3be61c81febb2c8b5b2f8d71615d93ab73a20f097daf5f1fe88b31e5b9a8226d` |
| `CP5L3R50ProjectAlignedAnchorUndo` | `b06-1/CP5L3R50ProjectAlignedAnchorUndo/receipt.json` | `bb0da48b158a41b392ff7b197f8a1594d03e80306b7059c12d29dca2f6705cc8` |
| `CP5L3R50StampedAnchorAgreement` | `c01-1/CP5L3R50StampedAnchorAgreement/receipt.json` | `689e64876df05c63ae813d45c0ebd5bf08608cd670a8687c70ca84e2af556c38` |
| `CP5L3R50OffsetAnchors` | `c02-1/CP5L3R50OffsetAnchors/receipt.json` | `6ff5bc4d7d03aca311d589a6ef7cb869e9041b38f85d4d986d5b66284db0d4cf` |
| `CP5L3R50StampedOffsetLocalUndo` | `c03-1/CP5L3R50StampedOffsetLocalUndo/receipt.json` | `a604b3c1723508b3c5a29be688df7cba23129a80ed58db15ec66092694ae7f74` |
| `CP5L3R50OriginalStoredUndoFromAnchors` | `c04-1/CP5L3R50OriginalStoredUndoFromAnchors/receipt.json` | `3a578315d99d6e35ba9ce855789b85f4b561e000e98551f799b81473b9bb5835` |
| `dgamma` | `PACKAGE/dgamma/receipt.json` | `b47a32e2170c6c7ee90fe59fae144d50f95bf077b100c7cfa7110dc7fb2cef0b` |

Uncredited native diagnostics: A01-1/2 (explicit constructor indices under `%unbound_implicits off`), A02-1/2 (changed scrutinee motive did not convert). A01/A02 both passed on attempt 3; no exhausted retry or supersession. One shell syntax error before B04 dispatch started no native and carries no receipt. No cache refresh or dependency rebuild. D was incremental only; seeded package 207 had zero `Building`, empty output, and source/TTC pins identical to the accepted L3R49 package.

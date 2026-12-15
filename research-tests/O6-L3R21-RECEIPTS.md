# L3R21 — receipt index

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/l3r21/`. Times are UTC, 2026-12-15. Source `1b3c0a3b24f345911939125a67ade16730b9dc9d` → `54a1330eeb11cee65ce4b9bd9cdc5faba1f1e863`.

Proof native interval `2026-12-15T10:19:04.845178+00:00`–`2026-12-15T11:39:56.848280+00:00`. 98 starts: 56 guarded bindings (A 17, B 17, C 22), 42 uncredited nonpasses (A 13, B 14, C 15). A01-1 is a historical binding, superseded by A01-2. Peak passing proof 5,757,927,424 B. Proof natives were serial; the largest completed nonpass peak was 6,322,831,360 B (C23-1 timeout).

| Raw artifact | SHA-256 | Scope |
|---|---|---|
| `START.md` | `bfbe60d1cd47662abc16ead373e17a79ad51db12b7dcc2d8e3b5a4e123dab7d8` | Entry, prior acceptance, clocks |
| `prior.txt` | `938c0e4415e613f09271d3e1dad12b326ce0296e0e638163fe0b190762ffdaa9` | First raw record |
| `L3R20-REVIEW-NOTE.md` | `504d0cd7c2a5802902cf403f965cfd91ffb8cd0d7bd830827a513ba3e0c4a1a2` | Additive inherited review note, no P2 |
| `SOURCE-GATE.log` | `93264d012d10344304106ea5f8cfc0fb565ffd2412ff2d716cb835c32dc68a85` | Clean source, unchanged production/protected spans/census |
| `SOURCE-CLOSURE.json` | `0e14490291716b78c03bb6742e9e7d71be7e18bd02581e2c9f6f6fb5daae76a9` | 151-module textual import closure and hashes |
| `PROTECTED-ALIAS-REFERENCES.txt` | `01ba4719c80b6fe911b091a7c05124b64eeece964e09c058ef8f9805daca546b` | No protected unresolved or deletion identifier in the source closure |
| `PROOF-GIT.log` | `46b576c6fbbe031210b3bf821ce3b1dfe1a1404bc9deb830a33e28b831428998` | Guarded commit chain and binding footers |
| `PROOF-INDEX.json` | `5f7f714f7689c0d853f4213b95899b583ed7fd01fffad5657df0d010fd15948a` | All starts; one interrupted process with partial evidence |
| `C08-2-interrupted-note.md` | `2f59462511c9421e7eaf8d9eb28a642ff62e6b117d6e872c6da7cb6861aeeb3e` | Interrupted monitor chronology; no credit |
| `PROOF-PINS-VERIFIED.log` | `759fdb0c7600e354e8d6ac1959c1c723e9176471cded99ca31ac12a093586c46` | All 55 current proof pins rechecked after D |
| `VALIDATION-PLAN.txt` | `99f2e59d1de90046ed1b784029abf2aa8e21843a4aac09a6ce10e8c3135e6063` | Exact changed/new plus reverse-transitive dependent closure |
| `VALIDATION-STAGES-PLAN.json` | `989abb951e0d3209cb1d265836581f9df2f2dccb8730a95970f241ec26695433` | Topological guard groups before merging consecutive serial batches |
| `VALIDATION-DISPATCH.json` | `80f24fd1beb092fba97663b47097852ac76438e076807ed7c529b4b9f8d7cefa` | Actual topological validation batches |
| `VALIDATION-STAGES.json` | `72ac9266730fd8d5be0060a5f28c207b9e89ddd7faa4b0430e061ddcf7aa12b1` | Receipt/output hashes, timing and memory by stage |
| `INCREMENTAL-VERIFIED.log` | `11559231fe085ede30b17c50110aea1071d91333fdfdcda38fa9ef630fa35d2c` | Complete D55/55 and distinct package/207 |

| Validation artifact | SHA-256 | Native interval | Count / guard / individual peak / sampled monitor sum / conservative peak-sum (B) |
|---|---|---|---|
| `package/dgamma/receipt.json` | `3750cd1636613994ed27dbdcbfeb035d237eabfd7d36cefbaab7ab3fc2ee39aa` | 11:41:09.082052–11:41:26.248822 | 207 seeded modules, zero Building / 18 GiB / 1,029,275,648 / 1,029,275,648 / 1,029,275,648 |
| `d01-18/result.json` | `18278bf98bead20139375e3999b665c26cbb36bb13665119d9384e7f013ceb98` | 11:41:26.707420–11:41:28.991403 | 14/14 / 18 GiB / 298,139,648 / 597,000,192 / 1,162,641,408 |
| `d02-48/result.json` | `4f0837d90678440cfe33c610d5750373a46be663dbf784d34b5ce277ef4c0539` | 11:41:29.284241–11:41:32.025295 | 5/5 / 48 GiB / 297,058,304 / 297,058,304 / 297,058,304 |
| `d03-18/result.json` | `cb00882c259c5fe8dd8bcaad2067d0e672ce80bb4f8742cd23e190bbd8623338` | 11:41:32.262749–11:41:32.652051 | 1/1 / 18 GiB / 239,042,560 / 239,042,560 / 239,042,560 |
| `d04-48/result.json` | `5cefdbfd5b7765b27a7049714b482519febc26264a33c71798086392ee5d103c` | 11:41:45.190179–11:45:02.031216 | 35/35 / 48 GiB / 5,757,927,424 / 5,757,927,424 / 5,757,927,424 |

Light validations used up to four import-independent jobs. Heavy validations remained serial. The conservative bound sums terminal peaks of natives with overlapping native intervals; it is not the sampled monitor sum.

| Selected result | Guarded proof receipt | SHA-256 |
|---|---|---|
| Both actual original tapes from empty | `a02-2/CP5L3R21RetainedReach/receipt.json` | `1c8f51ed455c32aab268509fa6f1c3233781efad7ea883011a75ae32f78b2ad2` |
| Checked external word, both roots in the same order | `a04-1/CP5L3R21ExternalWord/receipt.json` | `34d0545f6cc822331fd7315dbc18b5139f107b8598484467ec6c728bbb7902ed` |
| Native Root0 external anchor | `a11-2/CP5L3R21RootZeroAnchor/receipt.json` | `95234602841a016f1905d412715aa99e937c2a903527341b6cfd9a51ceada67a` |
| Real stamped native births and shared-protocol yield | `a16-1/CP5L3R21NativeBirth/receipt.json` | `0df829ad2b167c75a1484f5080295b7d6a5828eb06d7817a96a790b5828b895e` |
| Located birth occurrences and exact source cuts | `a18-1/CP5L3R21LocatedBirth/receipt.json` | `7182cf5d00ccdd62576b12623f95dd1611081d1c138ee846f1f20ac761345e5c` |
| Uninterrupted residence with native final stamp | `b07-2/CP5L3R21RetainedResident/receipt.json` | `df7f3fafefdf7a20a99eefbd3921a763c25a2e5e236e8c37656484bbccfd567e` |
| Generic first-opening plan interpreter | `b11-1/CP5L3R21RealizeFirstOpening/receipt.json` | `a8c34cecdaf12a97a9e32747f61d8c83368995ebff491ca269ec14284edff703` |
| Indexed structural eligibility at the two different Begins | `b13-2/CP5L3R21RetainedEligibility/receipt.json` | `669354e20bafc80f415eded7172f4a6ff405b52b8bc1068dfbb9b998a8d6d1f3` |
| Computed demand coverage vs actual candidate roster | `b14-3/CP5L3R21ResidentPoolCoverage/receipt.json` | `e4bde04de4545eae0b9e9f32396324ade229c1a6476d7381c68c16e976edf904` |
| Actual hit with independent structural eligibility | `b16-1/CP5L3R21CertifiedResidentHit/receipt.json` | `2367889d7039c25494afa86ce3aeb6bf927ea9fa4b354e7a2dbe3708fa7e4a94` |
| Native own Begin for each current generated stamp | `b17-1/CP5L3R21ResidentOwnOpening/receipt.json` | `8a73f419ade19b084f366f2a9d57daf1305036e02e45a063149f71afe4bbe997` |
| Generic demand membership inclusion | `b18-2/CP5L3R21DemandComplete/receipt.json` | `de74ca405e538f443464784ff911e09fe55fbc82f7bade575ec61c4eb85dba11` |
| Consume every actual demanded resident and its opening | `b20-2/CP5L3R21CoverResidentDemand/receipt.json` | `e7085eb56e02bc86c37f8b9a24079e0456af958b54f543196dc5575fb4d36469` |
| CP3 actual retained registration tree | `c08-3/CP5L3R21RegistrationTree/receipt.json` | `6914e9f22c00a70d47c81fbe69656cdcd540653bf4a23dc991c5c20d06fb4b65` |
| No discarded generations in the actual tree | `c09-1/CP5L3R21TreeReadback/receipt.json` | `478008ccdf66b25fce3540096108bb9464342dd5c6b79980ba7f060c3a7e0881` |
| A9 from proved empty native occurrence domains | `c11-3/CP5L3R21ActualA9/receipt.json` | `f2eba91302a0376203fed0334c402b0c20e8b7a02be090c275eba66b60b2e500` |
| Generic current-map roster transport | `c17-2/CP5L3R21CurrentFromRosters/receipt.json` | `2a624afdc59720673fb7c60eb7e396544c8c0f9b4c87805c325fe2bdbcfe38a9` |
| Actual old CP3 same-inputs at both designated maps | `c18-2/CP5L3R21SameInputs/receipt.json` | `455d942e74745fae51e154bc63a8e456f7c6c86c2af78d33a683c93d031a9f89` |
| A9 at the actual same-inputs map | `c19-1/CP5L3R21A9AtInputs/receipt.json` | `63df99bf9e981e2d5632f0fb5a20272fce3f039b743413205575bb2139c5dc02` |
| Actual selected hit agrees with raw and stamped fixed maps | `c20-1/CP5L3R21SelectedFixedImages/receipt.json` | `17fa37791e458073cd82b7b95c5a9841bd25849dd72245aeb8d99416f343769d` |
| Readback at same-inputs registration tree | `c22-1/CP5L3R21InputTreeReadback/receipt.json` | `f43043c48bfa0c57a501e5e4a20eaa59ea7b57fe9fdb42395a7aff6ee03c5bc0` |
| Any chosen result on these inputs has unchanged pointwise scope | `c23-3/CP5L3R21RetainedChosenScope/receipt.json` | `933edc0fc9e381db8063a0b205b4aae52f65d25a6afcddefc274e6c2cafb75a9` |

Uncredited nonpasses: `a02-1`, `a05-1`, `a05-2`, `a05-3`, `a06-1`, `a07-1`, `a08-1`, `a08-2`, `a09-1`, `a09-2`, `a09-3`, `a11-1`, `a13-1`, `b02-1`, `b04-1`, `b04-2`, `b07-1`, `b09-1`, `b09-2`, `c01-1`, `c08-1`, `c08-2`, `c10-1`, `b13-1`, `b14-1`, `b14-2`, `c11-1`, `c11-2`, `c14-1`, `c10-2`, `c10-3`, `c16-1`, `c16-2`, `c17-1`, `c18-1`, `b18-1`, `b19-1`, `b19-2`, `b19-3`, `b20-1`, `c23-1`, `c23-2`.

`c08-2` has `spawn.json`, `rss.tsv`, `stdout.raw`, `stderr.raw` and `c08-2.monitor.log`, not a finished receipt. The raw output reports the missing direct `Data.List.Elem` import; the paid interrupted native has no validation or proof credit. No cache-refresh native was needed.

# L3R23 — receipt index

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/l3r23/`. Times are UTC, 2026-12-15. Source `33ce97161ffdaccc765e6280fff451aee3f0f2f1` → `25347751929ae6687bc0f5753398825f532c3924`.

Proof native interval `2026-12-15T12:58:13.602480+00:00–2026-12-15T13:21:59.968122+00:00`; 34 starts, 23 guarded bindings (A 5, B 6, C 12) and 11 uncredited nonpasses (A 0, B 4, C 7). Largest passing proof 1,849,114,624 B. Largest uncredited terminal peak 1,631,797,248 B. Proof natives were serial.

| Raw artifact | SHA-256 | Scope |
|---|---|---|
| `prior-verdict.txt` | `18e9de3908ef10cc2589322793c75c5269532491940b80d8d74868a69d7e20e4` | First prior verdict / published base record |
| `CLOCKS.txt` | `0e383ebc69b01a4f4a3bd96b9241e07478238e25f918caa7ff28c2f7189de31a` | Start, scope checkpoint and deadline UTC |
| `L3R22-REVIEW-P2.md` | `8ae819746e723f22594293ab6b86551d6db70b129996a734a442d1f414c3d405` | Prior review hash and additive resolver provenance qualification |
| `SOURCE-GATE.log` | `612704028ecb57b6eadcebea3b69c112f904341dd3ff6d7be2fbb6403160e733` | Clean source gate, production and R205 / census |
| `SOURCE-CLOSURE.json` | `fa5d54f73f05edbafec0f415c5d3c08c3bc20a956106b15755c23bba5519feb0` | Tracked textual dependency closure, source and Git-blob pins |
| `PROTECTED-ALIAS-REFERENCES.txt` | `daff7d2bbb8ed2016d50ba5081c93d9d8819805690ae33f814a7baacdd946cd3` | No protected or deletion identifiers referenced in code in that closure |
| `PROOF-GIT.log` | `d70f6e2586ddf5c607507a8e8748810e693d5a995aebe791de7cbeae16713878` | Guarded binding commits, parents and receipt footers |
| `PROOF-INDEX.json` | `157bd5b4cd41e1bd43377efaeeffda8b29d5dce532135074ba241fd19f5d35e8` | All 34 actual proof starts, statuses and receipt pins |
| `PROOF-PINS-VERIFIED.log` | `6ec696fcb4dadb97f499dc0a0fabf8e445f8a5aad633312e0bc5bd1d2b3069f0` | Reverification of all 23 bound proofs after validation |
| `B03-EXHAUSTED.md` | `91b0b7ff56b1672fb2bc6c8173a8e80d749af08becf257c9a75413e870de965b` | Reverted simultaneous inversion and retained-cut construction |
| `C13-EXHAUSTED.md` | `6f0e86a591c0167c1db037a049ce02a0228c9d780ffc7207dac5c86a0565df04` | Reverted concrete R21 wrapper; no selected-branch claim |
| `VALIDATION-PLAN.txt` | `722484b865df75c29485db4ad0b829e222336f417eeb611fa04f12aee2ba7799` | Exact changed plus transitive dependents plan |
| `VALIDATION-STAGES.json` | `c42bd827458185547e3ce5947a80db17207fbc74b7444491fbf10ca5b17d0df7` | Native intervals, peak bounds and every D/package receipt pin |
| `INCREMENTAL-VERIFIED.log` | `c56bb274f1e201f4b1be6b00c4595fb9584bb7b3bf336d8969386f5cc1ccf145` | D23/23 plus quiet seeded package/207 |

| Validation artifact | SHA-256 | Interval (UTC) | Count / guard (GiB) / peak RSS / monitor peak sum / conservative peak sum (B) |
|---|---|---|---|
| `package/dgamma/receipt.json` | `3f9c4565a81d699939e7e070b09b35c92ae0bf44493e44ae62729b1e3c563fe3` | 13:22:35.712199–13:22:52.760875 | 207 seeds, zero Building / 18 / 1,029,292,032 / 1,029,292,032 / 1,029,292,032 |
| `d01-light/result.json` | `72c2b36389dff91ffc6fc08e916492e5b4febe61ee6bdb9af0a5bd9993022614` | 13:23:05.534287–13:23:07.257170 | 10/10 / 18 / 327,761,920 / 917,585,920 / 1,127,956,480 |
| `d02-heavy/result.json` | `c59361e3a79f5739f8eb1468ef01b1e8f284970c725961e87310a438964c4e69` | 13:23:08.794803–13:23:13.082709 | 1/1 / 48 / 1,850,048,512 / 1,850,048,512 / 1,850,048,512 |
| `d03-light/result.json` | `089f12a6db45bf749b03028a54d1a23d19649c68a83ca489501df580e24c5158` | 13:23:13.301625–13:23:17.039572 | 12/12 / 18 / 319,438,848 / 827,588,608 / 1,229,127,680 |

Light batches used up to four pairwise transitively import-independent natives. The conservative bound sums terminal peaks of natives with overlapping native intervals. The single declared-heavy target ran serially. No validation failure or cache-refresh native.

| Selected result | Guarded proof receipt | SHA-256 |
|---|---|---|
| Exact live scan from accepted unilateral scan | `a01-1/CP5L3R23NativeGenerationProjection/receipt.json` | `d3aa7fd82ddd87621e7e5d58fff34bee95283789351e387970ebb40f00cf8eff` |
| Current birth from either actual CP3 final lookup | `a04-1/CP5L3R23PairedBirthsFromLookup/receipt.json` | `9ebac078f6a7c85a7fb8f10a907f91dbfc1eaf717d5c35d077432f7eb4e1fc2e` |
| Observed R21 final stamps 1@3 and 2@5 | `a05-1/CP5L3R23R21AcceptedLookups/receipt.json` | `416fe6ebe7785272767c7fa92546c16007b06e024ab66a4a2db10e907ba144dd` |
| Physical event membership or original discarded closure | `b05-1/CP5L3R23ScanPhysicalBirth/receipt.json` | `510497083ad1036e9429ba8dbd767701e04b5132d8b78928684051dd56efe0bb` |
| Classify final live origin; use R22 locator on the same scan | `b07-2/CP5L3R23ClassifyLiveOrigin/receipt.json` | `59dfed4198990f8aac4ab7096f95895c4244d43335c1542050b60d86240c6d4b` |
| Live generation progresses across one checked edge or is removed | `c05-1/CP5L3R23StampStep/receipt.json` | `ea554ba3e1174f5fcc80bbc886097b55a179b09e4a61587465a60a81cf4e26c2` |
| First removal from exact stamped suffix, or same final stamp | `c06-2/CP5L3R23FollowStamp/receipt.json` | `d461d02a4a65644c56a8138579a5c87b4c4745cc1da2c857e8737531f3de7d12` |
| Peer cut to literal current cell or first checked stamped removal | `c08-1/CP5L3R23TraceRetainedResidence/receipt.json` | `671f77517099bc8f49afc6ecc24732c9d3ac5772a42acf8ec956179ef03409da` |
| Both final queries through the actual consumed matches, retained branch only | `c12-2/CP5L3R23ResolveAcceptedLiveQueries/receipt.json` | `6b7e12f20fa60a0e5db60da3754b7cce148eacf89be1733a4ed785d7835e9fcc` |

Uncredited nonpasses: `b03-1`, `b03-2`, `b03-3`, `b07-1`, `c03-1`, `c06-1`, `c10-1`, `c12-1`, `c13-1`, `c13-2`, `c13-3`.

`c13-1` returned exit zero with compiler errors and is not a pass. `c13-2` and `c13-3` are genuine started and reaped timed-out natives, without a flushed `Building` line. The proof-index includes the original diagnostic and source/TTC pins where applicable.

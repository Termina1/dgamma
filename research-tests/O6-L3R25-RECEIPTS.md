# L3R25 — receipt index

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/l3r25/`. Times are UTC, 2026-12-15. Source `f37e49341fffd1c9a80f0894042eb23b71f03832` → `c008968290dc34b62cac7024fea2ce5f84ab6de4`.

Proof interval `2026-12-15T13:48:31.702722+00:00`–`2026-12-15T14:06:50.051377+00:00`. 34 serial light starts, 29 guarded bindings (A 6, B 6, C 17) and five uncredited nonpasses (A 2, B 1, C 2). Largest passing proof peak 372,654,080 B; largest uncredited peak 257,212,416 B.

| Raw artifact | SHA-256 | Scope |
|---|---|---|
| `prior-verdict.md` | `aed1eff8e663a27a527a7b4f0cd8c15dceab72b3876635800833e53350810e28` | First record: R24 house verdict, accepted seal and clocks |
| `l3r24-review-readback.md` | `7e50fd0f88a8f943e36568e0a8d695c681ded2773b13c44ebf0ad1b1612c27f7` | Prior independent ACCEPT, no issues |
| `SOURCE-GATE.log` | `a06e693f96f40c0b1520d94a3150ee10151e77557e283fcdb7dc64b316113a26` | Clean source gate, production and R205/census |
| `SOURCE-CLOSURE.json` | `6829681e87d6b158ab3fd22d2b35d64d8480d0507433df81d13fe588b5b96743` | Tracked textual dependency closure, source and Git blob pins |
| `PROTECTED-ALIAS-REFERENCES.txt` | `4f751739292537c92fbb39052113e957c47d30ec31ad66d6983c6284114028a3` | No protected unresolved or deletion declaration references in that closure |
| `PROOF-GIT.log` | `552b737d8b62daaa2edb3baaa27447228be021740a3a904f4c6cc152cc2e3288` | Guarded bindings, parent chain and receipt footers |
| `PROOF-INDEX.json` | `de0dc8b66a24acc44aaa780758f97520a3d552185b89c365a1f9dc2cba763d7f` | All 34 proof starts, statuses and receipt pins |
| `PROOF-PINS-VERIFIED.log` | `9d251867be678f03f5f1cd490178d45f42bea204b31823e4e0f20114d903a1df` | All 29 proof receipts reverified after validation |
| `VALIDATION-PLAN.txt` | `597f91236cec9b0b2e11792f17750cc86e8e58c2e63985d66e2f5bc61a17ff0e` | Exact changed plus transitive dependents plan |
| `VALIDATION-STAGES.json` | `d7bba01721e7e4fb54de709073f8db4e5a18e1359b33e8c15a8570c01d71f72b` | All incremental and package receipt pins, interval, independence and RSS accounting |
| `INCREMENTAL-VERIFIED.log` | `5f23123284d4cb5c88fa9e0e9b87305c3e5348d6150205f44ddfedb6f970b273` | D29/29 plus quiet seeded package/207 |

| Validation artifact | SHA-256 | Native interval (UTC) | Count / guard (GiB) / peak RSS / monitor peak sum / conservative peak sum (B) |
|---|---|---|---|
| `package/dgamma/receipt.json` | `8b4d257616eda47b79770c7226f21285c2037a78e42cb99e6d99eb8d2a08dc54` | 14:07:17.959043–14:07:35.072972 | 207 seeds, zero Building / 18 / 1,029,275,648 / 1,029,275,648 / 1,029,275,648 |
| `d01-light/result.json` | `7d28d83c1f7207e9b9c70b22b93735f6a52ea685d878a7e76f0358c3e114a2cf` | 14:08:09.542875–14:08:17.517367 | 29/29 / 18 / 372,310,016 / 1,006,632,960 / 1,236,434,944 |

Maximum validation overlap: 4 pairwise transitively import-independent light natives. The conservative bound sums terminal peaks of natives with overlapping individual intervals. No validation failure or cache refresh.

| Selected result | Guarded proof receipt | SHA-256 |
|---|---|---|
| Retained stamps excluded from final discards on the original scan | `a06-1/CP5L3R25RetainedNotDiscarded/receipt.json` | `76a68ac65bd53f26d80b431f877b440bb799b84b20cc97d18add59001aca929a` |
| Align the forward mapped stamp with the actual retained resident peer | `b05-2/CP5L3R25ForwardRetainedCoordinate/receipt.json` | `bd4019ff0b47a19f345ab5d7a27c310385639bf8e55d618828bb54b82ef81e0c` |
| Align the backward mapped stamp with the actual retained resident peer | `b06-1/CP5L3R25BackwardRetainedCoordinate/receipt.json` | `0614c7f2559a126f581e9ce41343eee96b466a16a0614f8922d32724e4dac981` |
| Both fixed child coordinates on the actual O21 A9 fold | `c03-1/CP5L3R25ResolveO21FixedQueries/receipt.json` | `da3aae0e611e823e9cd5244df52061f5e9e09b41cfb3648c1160a8901c7d2dd2` |
| Direction-local scope equality for any supplied R18 result | `c05-1/CP5L3R25RetainedChosenScopes/receipt.json` | `efdb9d5d12b0d39dc9d4813b25f3edbd62ef453ce11966fd0ccc1cc9576488b1` |
| Final child component and parent, with exact matched parent stamp | `c11-1/CP5L3R25ResidentRetainedProvenance/receipt.json` | `1afd0ed30a537e8d38b954dd7e1fa011b8307abbe61f03b398487f50c432c691` |
| Actual final static controls on the same retained match | `c14-2/CP5L3R25ReadFinalRetainedPair/receipt.json` | `d5b207f7fccf66cef870d3b352fee5498de66cbf655deacccb85cc7bff0bd96c` |
| Bilateral fixed child and parent coordinates and static provenance on the actual O21 queries | `c17-1/CP5L3R25ResolveO21StaticQueries/receipt.json` | `5bb6ad75776c3f00c1ee0f10bac9aeab91f4bd5e249141a27cc19215de5968c4` |

Uncredited nonpasses: `a05-1` (rigid event projection at `Here`), `a05-2` (opaque whole-index alias after constructor refinement), `b05-1` (uninferred transport motive), `c14-1` (binder collided with the implicit final-state index), `c15-1` (erased match projected in an unrestricted type alias). All exit 1 with one correctly attributed `Building`; candidate and diagnostics preserved. Two attempted receipt commits against nonpasses (`b05-1`, `c14-1`) were refused by the verifier before binding or Git staging; these are not extra native starts.

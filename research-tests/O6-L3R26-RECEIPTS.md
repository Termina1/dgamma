# L3R26 — receipt index

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/l3r26/`. Times are UTC, 2026-12-15. Source `71ab1779f00e52a00424c49d5e9eae3e1604e336` → `b41ab5ff916169853ccaef2ab95826178dfd56d9`.

Proof interval `14:13:58.489065`–`14:26:24.915619`. 27 serial light starts, 19 guarded bindings (A 3, B 8, C 8) and eight uncredited nonpasses (A 1, B 5, C 2). Largest passing proof peak 589,840,384 B; largest uncredited peak 288,718,848 B.

| Raw artifact | SHA-256 | Scope |
|---|---|---|
| `ENTRY.md` | `a144c36d20687a6cb9e8cc80122bfa5a2bba1c9b3f71becf1e9b9b1e1f5a6240` | Prior R25 and R24 verdict and seal clocks |
| `SOURCE-GATE.log` | `84e879063e5483a74907ae03bf6c6ac75d28ade01d8628c4e8b7d96df40afbe6` | Clean source gate, production and R205/census |
| `SOURCE-CLOSURE.json` | `c6afd1628662b5da10e0ac6c034a5ea91e3984f92025013271a645972bd80299` | Tracked textual dependency closure, source and Git blob pins |
| `PROTECTED-ALIAS-REFERENCES.txt` | `83bb88174976bd6b6c84746cd688bb2f6e2887d4d30d8593af67ece05a8a7985` | No unresolved protected or deletion proof references in that closure |
| `PROOF-GIT.log` | `359381f0e89009c5dbf689e7f9ae024665cbbac03696ed28161dd9b914ea9cc8` | Guarded bindings and receipt footers |
| `PROOF-INDEX.json` | `2834a3994ef9fdfe98ab010b1d445857a1bc2b1d3f673a769f737868148b2df5` | All 27 proof starts, statuses, source/receipt pins and serial interval |
| `PROOF-PINS-VERIFIED.log` | `7ff96551c0f1a91bd46450b9513e1fe1bc84e2eff358cafc864ec988bd6d1a28` | All 19 proof receipts reverified after validation |
| `VALIDATION-PLAN.txt` | `140b49fa824c8e22137b5fb274f9ca04cffc024636431bbd20f6a41f36b6c5b5` | Exact changed plus transitive dependents plan |
| `VALIDATION-STAGES.json` | `c1dd2c27cb10d919106e35730ee86e43c0b1350660b6e48b4af56e0bbe54066d` | Individual validation receipts, intervals, independence and RSS |
| `INCREMENTAL-VERIFIED.log` | `0f433586fe5f9b4d3366fad785f1855455feb0bcb312a8be18ae516beebf8950` | D19/19 plus separate seeded package/207 |

| Validation artifact | SHA-256 | Native interval (UTC) | Count / guard (GiB) / peak RSS / monitor peak sum / conservative peak sum (B) |
|---|---|---|---|
| `package/dgamma/receipt.json` | `d2d0ea33ed2f789b317b75168e0b99094262d095c2c56f3db9b17306cb117cc9` | 14:26:50.333407–14:27:07.422825 | 207 seeds, zero Building / 18 / 1,029,292,032 / 1,029,292,032 / 1,029,292,032 |
| `d01-light/result.json` | `093933d9cb47547c912abb04dd0a9802da5a523cc13de06602184d8c43fc0d2c` | 14:27:14.054734–14:27:22.893580 | 19/19 / 18 / 585,613,312 / 1,090,043,904 / 1,589,493,760 |

Maximum validation overlap: four pairwise transitively import-independent light natives. The conservative bound sums terminal peaks of natives with overlapping individual intervals. No validation failure or cache refresh.

| Selected result | Guarded proof receipt | SHA-256 |
|---|---|---|
| Join the R23 cut to the original scanner and carry exact discard membership | `a03-2/CP5L3R26ClosingCutDiscardMember/receipt.json` | `aeaabb63a753243cedeeab05e89460ac1a5c9cfbc5fcf540aa63e825371a95b3` |
| Checked origin and uninterrupted stamped suffix give the actual final cell | `b04-2/CP5L3R26ClosingFinalCell/receipt.json` | `5d69ac9d31a4aa57b49a6d2e8bd5f380860dbb09d86bf02ede0d1f8be525b6ce` |
| Literal R18 closing row at the queried raw key and its exact ordinal | `b05-1/CP5L3R26ClosingRowFromCut/receipt.json` | `da941355926673e27a1c082bcf8e28120c362150e4450c2a5d9490cab885f811` |
| Closing demands on both actual CP3 queries | `b08-2/CP5L3R26ResolveClosingDemands/receipt.json` | `35774da008e4cf1b1fc585403fc803701e0efaae3bc325f91ec9a8064e55ed65` |
| Ordinary control on the resident retained cells from the actual control packet | `c01-1/CP5L3R26ReadResidentEndpointControl/receipt.json` | `5df8870f31386094d30a5f75db15573f1a6a4d6f79f3bb6c51f72ecc6c880cae` |
| Chosen parent relation and coordinates agree with the original map | `c04-1/CP5L3R26ConstrainChosenParents/receipt.json` | `ce50eb74bfe27c5e57284fd635d62ce2c07561665dfb01622c3b55e547393c2f` |
| Both actual retained O21 A9 queries under any supplied chosen result | `c08-1/CP5L3R26ConstrainO21ChosenQueries/receipt.json` | `65c84b4e5d801a03606f60782ea422b5a0268f8388bbcd93dbbe6c6237c59c88` |

Uncredited nonpasses: `a03-1` (reserved binder); `b01-1` (implicit live index), `b01-2` (incorrect argument name), `b02-1` (rigid rest pattern), `b04-1` (opaque projected edge at the aligned birth), `b08-1` (missing direct `Data.List.Elem` import; exit 0 with `Error`, rejected); `c06-1` (non-generalized dependent scrutinee), `c06-2` (stuck identical-printed case lambdas). All had one correctly attributed `Building`; raw candidates and diagnostics are preserved. No retry received credit without its own passing receipt.

# L3R29 — receipt index

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/l3r29/`. Times are UTC, 2026-12-15. Source `808cb93f4254fe4e72f07a7d8a6871a4857f8622` → `67ddaa456b2c8fac5d7f57b27213e97519e1f37c`.

Proof interval `16:05:26.993762`–`16:12:41.035960`. 17 starts, 15 guarded binds (8 A, 4 B, 3 C), 2 uncredited elaboration nonpasses. Largest passing peak 729,776,128 B; largest nonpassing peak 255,328,256 B.

| Raw artifact | SHA-256 | Scope |
|---|---|---|
| `prior-verdict.txt` | `1d19613f0cd2fe5d51d974aa1de4736a37ce718054454144204751d5760ffcc8` | Recorded prior acceptance and shift clocks |
| `start-head.txt` | `f76f029937b94522c13974ece388a6a7c72fc96350ede27c0e37cacf4107299f` | Initial HEAD and local tracking pin |
| `L3R28-REVIEW-P2.md` | `283f5253ab56bb90a2b6a9f139a348611f11225ce123c9cd70e964718d58b7dc` | Additive P2 launch-hygiene payment |
| `DEPENDENCY-READBACK.md` | `fadb246d12454fa21d3ed686e579ab9e7aabecb5fbf71b9c38c474dcae3f16a3` | Exact indices, declaration paths, dictionary search and protected references |
| `SOURCE-CLOSURE.json` | `88fa8e64fedd54f8845495f2b3a8b6000ac83c708baef7008d81b86ae695d233` | Tracked textual closure, source/blob pins, protected and search scan |
| `SOURCE-GATE.log` | `18bd26408316cfba11ac6e8b87ef2f0cd21422468902aee6053578171b8f0424` | Clean lane source, production and R205/four invariant |
| `PROOF-GIT.log` | `fbeb14d4bfaae5c231984fc08fdbe9817444db4211642958486488732e8ad5df` | Guarded proof ancestry and receipt footers |
| `PROOF-INDEX.json` | `841795d5acfd65c6e39e233d616184f8c23f3d21303c0a609a7959a9a2a7f9d7` | All 17 native starts, pins and dispositions |
| `PROOF-PINS-VERIFIED.log` | `79fdfd263eea3b71ef0dcc278e7634744c0f50e1735ce0a1d6f6db82b571485e` | All 15 passing proof receipts rechecked after D |
| `VALIDATION-PLAN.txt` | `3f2db5a469ff014e21fd7ee55e4b11a420415b13994ab443bc6e4eb2cf39a112` | Exact changed + transitive-dependent closure |
| `VALIDATION-STAGES.json` | `64f35ac7282bae3be967f3e6d0a813fc24b6eec8cb712dc1574b4c127aa69a5e` | Native intervals, per-process guards and overlap bounds |
| `INCREMENTAL-VERIFIED.log` | `70590c09875d1e2d5a58042bbc90617e22d37ed2d2235bc47b68924aeadf60c7` | Exact D15/15 + separate quiet seeded package/207 |

| Selected native result | Proof receipt | SHA-256 |
|---|---|---|
| Full child retirement provenance | `a08-1/CP5L3R29TransportRetirement/receipt.json` | `7cd58d053b374c18e8ecb2f372a29ec0d42f642e02308fc4213fc70e534381d2` |
| Lockstep registration discipline | `b04-2/CP5L3R29SyncDiscipline/receipt.json` | `0e70e881c377aa5a656401910defc996595f1ce597ffd5a10eda5b4aecbead96` |
| Right 21-edge discipline | `c01-1/CP5L3R29RightDiscipline/receipt.json` | `57e24823ad92a9879c97cbba075f5f9c584ebb79d8325bdeb679f98946cce2a1` |
| All 14 exact CP3 premises | `c02-1/CP5L3R29AsymmetricPremises/receipt.json` | `611c104d7bca2c953b5e4fdfe0ec2ff2f665dcd5f4a4a362dfd916e103fb1a3b` |
| Total `Not L3R19ChosenConfluenceObligation` | `c03-1/CP5L3R29RejectChosenObligation/receipt.json` | `bec7c4fa38a167cfde4d00a4e8c712b216f6be70f97983d2505ac1e7e1ff4509` |

| Validation artifact | SHA-256 | Native interval UTC | Count / guard GiB / largest peak / sampled peak sum / conservative peak sum (B) |
|---|---|---|---|
| `package/dgamma/receipt.json` | `fccccddfa1c914577bc759c70ec6a1c71408a4025e7b6a01c0f4421055e76788` | 16:13:06.558711–16:13:23.581384 | 207 seeds, zero Building / 18 / 1,029,292,032 / 1,029,292,032 / 1,029,292,032 |
| `d01-light/result.json` | `f69adf9964c8b6853e6137ab7a3c6c8d8bba829343adab63421fa5d6c058339e` | 16:13:32.024807–16:13:34.899796 | 12/12 / 18 / 294,469,632 / 331,251,712 / 1,063,157,760 |
| `d02-heavy/result.json` | `b2d9e8523eac65f56b0e13229d241d5663e410162734f5b305bb5e6f6297330f` | 16:13:48.134574–16:13:52.302919 | 3/3 / 48 / 723,697,664 / 723,697,664 / 723,697,664 |

Light checks reached four pairwise transitively import-independent natives, checked by interval against the import DAG. The conservative bound sums per-native peak RSS across overlapping intervals. Heavy validation was serial. Package is a distinct invocation, not a D target.

## Uncredited starts

| Native | Disposition | Receipt SHA-256 |
|---|---|---|
| `a01-1` | Exit 1: Undefined `name` in the constructor under `%unbound_implicits off`; explicit constructor binders passed | `fe0a34020850986dc7ab7118587d8eb71f3f4eb5a479e9c2e0ee04dbe1546766` |
| `b04-1` | Exit 1: Could not convert cursor alias to the forced middle state; direct native tail fields passed | `2a37e9d24dcaf3af3f6110a906df73a4325ce1eb1c9fc5250eb62bdcdcb839ac` |

No dependency rebuild, refresh, unsafe proof, inherited exhausted retry, or aborted native.

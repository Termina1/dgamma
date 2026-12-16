# L3R28 — receipt index

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/l3r28/`. Times are UTC, 2026-12-15.
Source `e6265e8c93bdf8b8151d6fefc41a75b6926ca326` → `5dc820525a9fdc375ad07a1ce56e8a8ae7eebfbf`.

Proof interval `15:01:47.749364`–`15:53:23.394076`. 48 starts, 31 guarded bindings (A 8, B 4, C 19), 17 nonpasses (A 8, C 9). Largest passing peak 4,254,908,416 B; largest nonpassing peak 51,760,021,504 B (guard terminated, no credit).

| Raw artifact | SHA-256 | Scope |
|---|---|---|
| `START.txt` | `bb56ee8a6a974d31dc4ed99a2c55896ee24f338b12cf38134c06aab91ea83ccc` | Prior accepted source/seal and clean lane start |
| `RULINGS.md` | `cc0b044cd3242c503ce6f5cfadeb112fc553a3aab58946553c9cf1cf68271bda` | House rulings and original launch-orphan handling |
| `a01-1-drain.log` | `ee4f290ce572e77fb12cf3f293f983fb9ebe15061328b14a34122b989f2427db` | Own orphan identity and observed process absence; not a wait receipt |
| `A01-STANDSTILL.txt` | `f5419e4d0845d64cfa2416c87813aee98d4510cd20dc71367fa8515cdb52bf8a` | Exact reverted A01 attempt and receipt pins |
| `SOURCE-GATE.log` | `0958a67bc5cfd3a6a82aa72e03c25b049fab9115cfac131b0bea23dea2b5e887` | Clean source, unchanged production, protected hashes/spans/verbatim census |
| `SOURCE-CLOSURE.json` | `0b164d14dcca6a9f214765ee0552b3d7727c42d98e34e1fa0dadfe6db1dee014` | Tracked textual import closure and protective-identifier audit |
| `PROOF-GIT.log` | `b20e5c1280ca8601eca0fe6abb323bb008fbd3641654130ccdd4907f6f492287` | Guarded source commit ancestry and receipt footers |
| `PROOF-INDEX.json` | `c972863c57cb8d747a426387dfca089d4e724d36dc7e95bbf57dc1169a90b4ac` | All 48 proof starts, candidate and receipt hashes |
| `PROOF-PINS-VERIFIED.log` | `d82f0099fc98b12d8bbfd4b5381932e39ae9afae740e9113dc207fbbd39c9d18` | All 31 passing proof receipts reverified after D |
| `VALIDATION-PLAN.txt` | `595964ed6d84834ebad0ebdbbdadd19d8048da779913ece495327ab2a692fc85` | Exact changed plus transitive dependents plan |
| `VALIDATION-STAGE-PLAN.json` | `14ae54c5823048080546e396789f4c980222de28ae7bef8be5690ef9a5870cab` | Topological light/heavy batches |
| `VALIDATION-STAGES.json` | `89aa768f70cbebab66773f169a26dcb4e1222fbb7b35c54bd821a95127864636` | Validated native intervals, guard and RSS bounds |
| `INCREMENTAL-VERIFIED.log` | `35c88077a1bdfbae290c3be21358d959399c63e3a12faff5e23b86f27d237aa6` | D31/31 plus separate quiet seeded package/207 |

| Validation artifact | SHA-256 | Native interval UTC | Count / guard GiB / largest peak / sampled peak sum / conservative peak sum (B) |
|---|---|---|---|
| `package/dgamma/receipt.json` | `99e0370212aa87ff6fa05708105def80a004a9348d526d847e1b36e9a79a8573` | 15:54:49.627756–15:55:06.977094 | 207 seeds, zero Building / 18 / 1,029,259,264 / 1,029,259,264 / 1,029,259,264 |
| `d01-light/result.json` | `8fccffa0326420a743635ee285bb8b87b6b39e48a326b22efc6e6d353fc0f86f` | 15:55:54.410473–15:55:55.068008 | 4/4 / 18 / 282,279,936 / 282,279,936 / 1,074,085,888 |
| `d02-heavy/result.json` | `d1f1c79e516872909340f9c57c18c0bcfe88460ebccf5aa4c5385f1cf4eb6ed0` | 15:55:56.025466–15:56:11.792327 | 11/11 / 48 / 1,626,505,216 / 1,626,505,216 / 1,626,505,216 |
| `d03-light/result.json` | `7bce7bca032da60fa7ea126d12697a8b29ab15e35d0d68dae96645fa26d84919` | 15:56:20.928729–15:56:48.062382 | 13/13 / 18 / 4,423,745,536 / 4,423,745,536 / 6,171,148,288 |
| `d04-heavy/result.json` | `d06fb052847f0c12d72c0fb4d54af0db0423aa011e4bbca151b4b1ce43372cfe` | 15:56:48.313210–15:57:11.557047 | 3/3 / 48 / 476,577,792 / 476,577,792 / 476,577,792 |

Peak validation overlap: four pairwise transitively import-independent light natives, checked by interval against the import DAG. The conservative bound sums terminal peaks of natives with overlapping individual intervals. Heavy batches were serial. No dependency rebuild or refresh.

| Selected result | Guarded proof receipt | SHA-256 |
|---|---|---|
| Checked entire asymmetric right word | `a02-1/CP5L3R28RightReach/receipt.json` | `7348c970214dfadf0cd2ae83f5c425761959278f413350525b9319e8b0cfd82d` |
| All-name right final lookup | `a04-1/CP5L3R28RightInactiveReadback/receipt.json` | `1132038797ce3e633598dba320a4be363be29a85e876c281b5f8d52d0b1fbd9f` |
| Actual literal external word | `a06-1/CP5L3R28RightExternalObservation/receipt.json` | `5ae8e63ddc16fc52d1d8ba29c82d356b0cd54ce2a4e9bfb4c582e1f90a4be322` |
| Actual right removal cuts | `a09-1/CP5L3R28RightRemoveCuts/receipt.json` | `964672b913721dc2ac1b506d57202af7b3b66a91defe410235b875ecc11dee52` |
| Exact right alignment and component totality | `a10-1/CP5L3R28RightCapital/receipt.json` | `0067c2d072025a900dbadce4af2a704deb8cd754284f18f116ead58aa4287f2a` |
| All-map endpoint rejection | `b03-1/CP5L3R28RejectEveryEndpoint/receipt.json` | `e8edd010038d4ab4d5f70ae1d94ee4b25d269133440ef2903274c9423eea207d` |
| Rejection of a supplied R19 chosen result | `b04-1/CP5L3R28RejectChosenResult/receipt.json` | `2865f7ec9cf8ef059db7ea24a284939a395b7b1f9294a9c1ae686be8c697789f` |
| Exact bilateral current and historical rosters | `c04-1/CP5L3R28CrossedRosters/receipt.json` | `b5b7da6813225d137f0e018491821280f4e9a505884770bc531808a9f933e7eb` |
| Both native left omissions | `c05-1/CP5L3R28LeftOmission/receipt.json` | `b34e5e4e346e3b27f20905f12971f6f324a0310b3d490721f72f1dea31a0b91a` |
| Whole CP3 SameInputs on the actual tapes | `c11-1/CP5L3R28CrossedSameInputs/receipt.json` | `960fc708d0ab5bd2cb07e4e72f0323cbd6d874b49a438e040670fc51e4ba26d2` |
| Right child-1 native yield | `c16-1/CP5L3R28RightChildOneYield/receipt.json` | `6f3abd1ac2345b9445c35dc08c25326fc033b21e44d92d71dc6d0591b0db8056` |
| Right child-2 native yield | `c17-1/CP5L3R28RightChildTwoYield/receipt.json` | `fd3b8d67b6f6cc4e4adc1d19ba6926dc0b3952b9a2f3bb81e7655c3863f92c9b` |
| Whole native right independence | `c23-1/CP5L3R28RightIndependent/receipt.json` | `8c235c26bc9ce9e5b89859d5b649f2083a0cdf0d90b0875777f21fd242d495e8` |
| Generic state/tag determinism, no tape equality | `c26-2/CP5L3R28AgreeCursorHead/receipt.json` | `53226e222498d9142428c2272130df2c0ad5a60f0f6efa08911fa57ca966c03d` |

## Uncredited starts

A01-1 has no receipt. `a01-1/CP5L3R28RemoveSuffix/spawn.json` pins the exact native launch (SHA-256 `65132d337f60be18f7ccb516e3b1842075e9fdc7bd783a5a683c3a45f367c3c2`), then the outer wait failed and own PID 43250 was authenticated and drained. It is counted, not credited.

| Attempt | Disposition | Receipt SHA-256 (path in `PROOF-INDEX.json`) |
|---|---|---|
| `a01-2` | 185.366s timer (combined execute off dependent R7 endpoint) | `9a58444606c33e166dbfe14009406a470b8d6e5fafe4e782c9df5af525da2309` |
| `a01-3` | 210.469s timer (split guards inside combined constructor) | `cdf7954b4787d9a1e6dca8aceed7d526746fb5e0e6eb11127b0f64774ec84d7b` |
| `a03-1` | distinct checked proof fields did not convert | `607de914a46aadc3ac6b5f54d30b43eea0cfedf800a6860e6f9d97fba1c99b14` |
| `a03-2` | `trans Refl checked` versus `checked` | `04c14f91156bfd80d5c47a1cf97454ddbeefbcbc79c3cbcfad6ce619eef8d87f` |
| `a03-3` | local `stitch` capture conversion, exact prefix record identity not established | `cdbd43b183d799914d9141199e336f59d29900c92fba75934df41b8f8e05f82e` |
| `a07-1` | exit 0 with Error: direct checked-word import required | `dd8ce3d4389a87cd66dee063918838cccc0e5c577f70b149853b8eddb7d94436` |
| `a08-1` | parse diagnostic at reserved `prefix` binder | `e135ea8f76c35d677c915887c45fddbec885d92403e62194639cf91990e1b88c` |
| `c02-1` | exit 0 with Error: direct Coeffects import required | `3a39adcc47e69282a96314d648969e2c29545e4035a45dea111fb762bf39ecf9` |
| `c09-1` | ambiguous pair projection | `345d17cc54bfc9df1c498fe905063bde2088d27b9bb2c6e48db6504ec4580465` |
| `c18-1` | 150.128s timer, direct child-3 yield | `31eed3442b1599b9d7516877bf6f450269f6f90fda41ee490025ac2caaafe225` |
| `c18-2` | 220.540s timer, separated source read | `388c0872a6d66e8b635df9403cd5213460207266c0d40948b2f331cba6f2cd7a` |
| `c18-3` | 48 GiB guard stop at 146.345s, focused source projection | `35cbe0bdc9f0b4045415ad4d53997056d25153bc328c7cdea416726ed4e2f09c` |
| `c26-1` | constructor source binder forced by source-state equality | `68a81b144eb1134f6f99222efde71a0985431d8e14e4dc90525055749c204285` |
| `c19-1` | 150.070s timer, direct right tags | `84040ed0900a00e29ba7a03156b75feaa2472711005b1ff6ff7c0f69946950b4` |
| `c19-2` | 150.110s timer, concrete common-head state/tag chain | `02ed70b7f1ab63d3f119bce96427ece9dc4a1a891b886686571617c578f101d7` |
| `c19-3` | missing explicit suffix index of `consumeLead` under the generic `alignedAfter`; no fourth attempt | `828afc5b24999572bf420e9ed1c0a1f3e742c4a4fbc72e0a0074845513808010` |

Exhausted A01, A03, C18 and C19 were fully reverted. No old exhausted or parked seam retried.

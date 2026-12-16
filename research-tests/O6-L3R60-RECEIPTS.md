# L3R60 — receipt index

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/l3r60/`. Base `d6a938b1367b8b19f28e1f5127c509e661c6b14e` → source `40dc49ba83baec57c38019f020e44d43b83aebc2`; 47 new modules / 1,954 lines.

All natives used guard 18 GiB. Native intervals and kernel/sampled maxima:

- proof: 64 starts, 2026-12-16T05:32:39.391702+00:00 to 2026-12-16T06:07:00.225536+00:00, peak 325,025,792 B.
- validation: 47 starts, 2026-12-16T06:07:41.300179+00:00 to 2026-12-16T06:07:52.958809+00:00, peak 325,058,560 B.
- package: 1 starts, 2026-12-16T06:07:59.797592+00:00 to 2026-12-16T06:08:17.693556+00:00, peak 1,029,292,032 B.

D: 125 actual pairwise transitively import-independent overlap pairs, at most 4 live natives. Monitor-reported live peak sum 1,028,947,968 B; conservative sum of per-job peaks over actual live intervals ≤1,238,368,256 B. The closure is exactly all 47 new targets (no pre-existing reverse dependents), with 118 ancestors prechecked, nine ready layers, no heavy target.

| Raw artifact | SHA-256 | Scope |
|---|---|---|
| `START.txt` | `223ab32a7188fff030f2c59c25a7ca67fb3a6d2aab419b62903afe0fdbf948dd` | Accepted predecessor and clean tracking readback |
| `HOUSE-NOTES.md` | `de095094196425861826f96d2f25a388b85bd11b8a8c0bb805c02031129d73e3` | Clock, landing-only scope decision and observational overlap |
| `SOURCE.full-index.diff` | `84e291571483d954911a84ff6097990044229935206a864adbb570a33ac65f62` | Exact source-only diff |
| `SOURCE-IDENTITY.json` | `a3da9166a00542e64bcad5bcd038488ba65106b84abe730ccb13b0f65aa4ecf2` | Source SHA-256, Git blob/TTC and every guarded source binding |
| `PROOF-INDEX.json` | `68e5fcd133b42492047af4a340f4b66b8174d0ed299cd9c9df297ef2f9e744e2` | All 64 starts with receipts, stream hashes and bindings |
| `VALIDATION-INDEX.json` | `65d14b6ca6e1fa3f0e135aa589eaac98a38ba22de77d67a3adb6b2bbe9600bd0` | All 47 D receipts and separate package/207 seed/receipt pins |
| `D-PLAN.txt` | `40aa7c26a95ee5c340dea2a62a91a546351c9cae32dcaf29e3f3d84ba201bdc5` | Exact changed + transitive-dependent closure |
| `D-PRECHECK.json` | `fa50ef79723aed33bb3582cf0054a4e768a13013bcbb6e465f9df9dfe8a3ac44` | Independent layers, inherited ancestor cache and disk checks |
| `D-OVERLAPS.json` | `79e30d78b87a0848d07d7ca2d88a48ca8d7a6438555624a6db5e5b258a95c561` | All actual overlapping, transitively independent validation pairs |
| `A01-PRECHECK.json` | `56486d60daae900de22102d9e4461ec7cfc23d288d956a3f376d76a0d04f430b` | Direct-support seeded availability before first proof |
| `LANDING-PRECHECK.txt` | `2973a0419640e007bc17d3d00a6d272fe3d3da6fa3cf7eca97c55a45d256a824` | Relevant production TTC presence before landing preparation |
| `COUNTS.json` | `481bc3eba4dc0f12fceb14b741a3863484b99b0b569a580eb32f2fd7dc809002` | Source identities, exact counts, clocks and RSS |
| `TERM-PATH.md` | `23ac4419c4dc23401a356c3d3b1213a653079e9960714e178a37ba6a15ce101c` | Source readback including physical-only CP4 recovery |
| `RESIDUAL.md` | `a2f8eaf679070ba10789a51a8015728a7053407e8f696bbe6cbfbbf30c76dfbf` | Exact scope/producer boundary and remaining ambient steps |
| `A24-STOP.md` | `a3b363f62e6716f4e529dab52cc583d3695b1f3c1cb1770d26ef8242833587bf` | Exhausted original guarded-empty producer and revert |
| `FINAL-VERIFY.log` | `95ea9dff3054bae5b19b2456af3fdebe8453e7ee419bf982bb53a114982a0641` | Verified incremental closure + quiet seeded package/207 |
| `PROOF-PINS-VERIFIED.log` | `a9e01e86097d0cb04a77cdf9a49487b57f1f18eb33972bf3cb2d30fb1d714153` | All 47 proof pins still match after D |
| `FINAL-QUIET-GATE.log` | `fac67e988da1baccbe8980f6bab7d1593c7192443259ea370333dde325c538f5` | Clean lane source, frozen production, R205 and census |

| Selected proof bind | Target | Proof receipt SHA-256 |
|---|---|---|
| `a18-1` | `CP5L3R60ReadForwardInside` | `bf9f4205a27d67cc2ad1c04ae0e3f0f806bd2f9bbd7fb861106066a87b026da1` |
| `a21-1` | `CP5L3R60FoldPrefixPlan` | `9f3aef998beccc6ac012fb28e5ef8db4f46d0c679ba30f790d4bc0a9786608d9` |
| `b05-1` | `CP5L3R60GroupActor` | `d193f832a39c9cce7285aabfc56b087a361ddd188d3bfcb9f2667932d909ff3c` |
| `c07-3` | `CP5L3R60FoldCapturedBlock` | `885ea444404bde00b33ae618d2fe014b27fdadc6af52047afa7104fe95123d40` |
| `c11-1` | `CP5L3R60RecoverCapturedBlock` | `42ca74a30c60e81f2f1ba625b48e6c42b6632f16c12569c08300d4c6714a9676` |
| `c12-1` | `CP5L3R60CancelCapturedBlock` | `5e438223da953207195d59335e091aee472213402ec98dd76aad1bee9a2365a4` |
| `c14-2` | `CP5L3R60ReadLandingAdvance` | `9233609a1289b77f60d405851569e2b7de9693f0c8f89a410a6be0beaac7cb08` |
| `c18-2` | `CP5L3R60LandingNotNeutral` | `908c828a395d24e25af3d62323e1a4d7db9937a98d67f0aa3c4b3b3b9c334948` |

17 rejects retained with no credit: A02-1, A05-1 and A19-1 missing direct definitions; A08-1 partial-relation index conversion; A10-1 missing constructor binders; A13-1 identifier parse and A13-2 private transitivity name; A24-1/2 tag-pattern refinement and A24-3 coverage (exhausted, target reverted); B01-1 missing direct R48 defining import and B03-1 variable collision; C07-1 explicit constructor parameters and C07-2 relation index; C08-1/C14-1 physical state index; C18-1 implicit physical cut. Exit-0 `Error` in A19-1/B01-1 still rejected. No interrupted native, dependency rebuild, cache refresh, FULL or protected call.

Separate `PACKAGE/dgamma/receipt.json` SHA-256 `af695087ea2cf6bf525ec0ae688ae7ccad583cd3c3c3d2e1d1b6cba913693203`: zero `Building`, empty output, identical 207 seed pins to L3R59 (`c9b3ad653c713fe68dd2ad67d35b3e10e0a6d3fc5334d4d6e51707f5a7a0f0a5`). Complete proof/D file pointers and hashes are in the two indexes.

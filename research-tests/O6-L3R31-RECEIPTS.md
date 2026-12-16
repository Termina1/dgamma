# L3R31 — receipt index

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/l3r31/`. All times UTC, 2026-12-15. Source `ec42d8715b54ff7081afcd1e203997838cb71c84` → `6ec8e7db94103174c3b048b8bca4341c7d4cde41`.

Proof interval `16:41:02.133989`–`17:04:13.025658`. 26 starts, 18 guarded binds (8 A, 6 B, 4 C), 8 uncredited nonpasses. Largest passing peak 6,190,333,952 B; largest nonpassing peak 51,920,535,552 B.

| Raw artifact | SHA-256 | Scope |
|---|---|---|
| `prior.txt` | `f894f92272ea16a5748be89b60e628a82d80e082573ba358e672ab2ba4561ed5` | Prior verdict, seal, clocks |
| `L3R30-REVIEW-READBACK.md` | `68641d488ab72f4eaec396afb6d049d5a65a9ca0b812f2cff0471f477eee936b` | Additive fixed-dictionary qualification (P2) |
| `SOURCE-HEAD.txt` | `33ed6b6b249c1fc29c775347d5c984e28347b2dce58052742fc28e2225061c89` | Source HEAD/tree/tracking |
| `SOURCE-GATE.log` | `0e36c1e5a1c25fedfdd3f7f7015ca3451bf2dc17183971b90ff49e5c61ac0ee7` | Clean source, unchanged production, R205 and census |
| `SOURCE-CLOSURE.json` | `d1dfdbb138defedb81386d3d38c955d1c2efeb37d60787e746a8bc6a6d0602f7` | 555 tracked textual modules; code hits and search audit |
| `C-PROSPECTIVE-DEPENDENCIES.json` | `4d7e42fd82e6ff3ef7c10d4a861783cf84269dd514b2871745438ab7c1cae835` | Pre-dispatch targeted R20 closure and clean C02 producers |
| `C-TERM-READBACK.md` | `e531e7a2013fec30da24e21426bef2556b591f3af7d9494d06ff493267b713bb` | Authorized C03/C04 term-path and search readback, not a compiler trace |
| `C-PRODUCTION-SEED-PRE.sha256` | `c0d1fdec62eab91e46ffe7ff45a2b4a355da0386dd7ecbfb3958915f6ed6ef2c` | CP4SupportSolution source/TTC before C03 |
| `C-PRODUCTION-SEED-POST.sha256` | `c0d1fdec62eab91e46ffe7ff45a2b4a355da0386dd7ecbfb3958915f6ed6ef2c` | Identical CP4SupportSolution source/TTC after D |
| `PROOF-GIT.log` | `1d19c5ebdc115b4346a40fe4b4d7e76432811aeba73d89013a384705ed890554` | Guarded source ancestry and receipt footers |
| `PROOF-INDEX.json` | `34787967df758cbce1ea81dfdd1880302042ecf24411a54a56f0408f0e677e90` | All 26 proof receipts, pins and dispositions |
| `PROOF-PINS-VERIFIED.log` | `636f9c4916afb7e6056d8a79ac510a7593d1edea45fda577f118b2fe0e0d28e0` | All 18 original proof pins after D |
| `VALIDATION-PLAN.txt` | `3c255abfe06b37e86e4f1305f75efc4b871ee8f57bbde87adcdd369d4fe34939` | Exact changed plus transitive dependents |
| `VALIDATION-STAGES.json` | `d101e78a38fac5056ac0b5ba4f00f553906ece68def3dfaf12a6915acaf02b0d` | Native times, guards, SHA binds and overlap |
| `INCREMENTAL-VERIFIED.log` | `11ad01c1702a78cf9af13c9761f3cfa4071765c9cd70a2609e671fb81b5fb55d` | Exact D18/18 plus separate seeded package/207 |

| Selected result | Proof receipt | SHA-256 |
|---|---|---|
| Root4 external anchor (physical and input slot 1) | `a03-1/CP5L3R31RootFourAnchor/receipt.json` | `a4296e81b16328d0d3782f7a2ed711b33dc4a6d3e73e8e4ca346e0a8118aef60` |
| Both query directions to four native R18 sources | `a05-1/CP5L3R31MatchedResidentSources/receipt.json` | `13fa0c36f0668db255f1a6e1fbbdad1cfe3a46b8211c79f7d9901499c7fb5d79` |
| Actual pending slot/tag at those sources | `a07-2/CP5L3R31ResidentScannerSlots/receipt.json` | `eaa7708272ab3eb3d21303f175d1e131629b7253daeedf7723b3d7912a5264b3` |
| Matched parent tied to the actual Root0 anchor | `a08-1/CP5L3R31AnchoredParent/receipt.json` | `53cae09790e3b88d7295db28eaf7e565073be2a7b46f0506a8c3d6e3557fb35a` |
| Whole R18 fixed-birth evidence at original R21 inputs | `b05-2/CP5L3R31FixedBirthAtR21/receipt.json` | `2a8484bc5aede8e78e567836d05538537470f2520b5ceab2c3c57ecd83438353` |
| Independent actual A9 and exact nonidentity images | `b06-2/CP5L3R31R21Admissible/receipt.json` | `452d2d46fb68ad506919881501a6f183e7d6f7562e9c8ad34aaa62287d128f5d` |
| A9-conditioned original R19 chosen obligation (Type only) | `c01-1/CP5L3R31A9ChosenConfluenceObligation/receipt.json` | `e5d9ae869bfb4c09eb06ad272eb854c9f8ebddbb381cee0a4588c2a543dfb2b3` |
| R7 14 premises, R13 A9 and exact R20 patched endpoint | `c02-1/CP5L3R31CrossedA9PatchedEndpoint/receipt.json` | `0d88db24a294a0b9b96d9817076815fb2d3357fd1b3e032d91acf99bd291a4c2` |
| Restricted R19 chosen-result twin | `c03-1/CP5L3R31A9ChosenCrossedLegacy/receipt.json` | `4dfcf88accd97b2eecf4ac88a7f87ae9535f67c471fab64d54e3b6ae8d53270a` |
| Full restricted R7 positive control with actual A9 | `c04-1/CP5L3R31CrossedA9ChosenControl/receipt.json` | `0fa90fe12a904808c3c091270b4786ca8845448e245f68171c2414c1e3de4e60` |

| Validation artifact | SHA-256 | Native interval UTC | Count / guard GiB / largest peak / sampled peak sum / conservative peak sum (B) |
|---|---|---|---|
| `package/dgamma/receipt.json` | `a51997e1007e68a07e65b6292be3ae4d2ed1508ca7fdc4cc096bf0356e2a46e4` | 17:04:35.409687–17:04:52.294800 | 207 seeds, zero Building / 18 / 1,029,275,648 / 1,029,275,648 / 1,029,275,648 |
| `d01-light/result.json` | `fac8d18a69b72d2507e2cadd68487c05e7872d9e68a336a6c01a824a9dd078f8` | 17:05:08.835276–17:05:11.441494 | 4/4 / 18 / 618,414,080 / 618,414,080 / 1,457,586,176 |
| `d02-heavy/result.json` | `b78ce5be4ccbfac505c811f03790a68f25ad1c6da964236aad4d44a9ec50865d` | 17:05:31.323812–17:07:04.681822 | 14/14 / 48 / 6,190,186,496 / 6,190,186,496 / 6,190,186,496 |

The four light natives overlapped and are pairwise transitively import-independent. The conservative bound sums terminal per-native peaks for overlapping actual intervals, including subsecond checks. Guard-48 validation was serial. Package is a distinct invocation, not a D target.

## Uncredited starts

| Native | Disposition | Receipt SHA-256 |
|---|---|---|
| `a01-1` | projection of R21 case-defined resident did not reduce to the native birth | `76c35fe95d0e013ca54ac8f7a92872023d5db7667aa53e899dff183361d8d241` |
| `a01-2` | reserved identifier proof in local parser | `aa2801c24d06b498de1ff4059123e22f6f7ffe3143d44b17445050a564198f0e` |
| `a02-1` | local helper declared after its use | `44cb89ca3efea924706d01aa49fa3abb74d5506952e1f4ced6c3fd9e55c31d4a` |
| `a04-1` | reserved identifier prefix in local parser | `1de6ab5c0aac302a364cbc865358d992998ab272a1cd9080a45a6ccb9cda632d` |
| `a07-1` | RSS guard stopped tuple case version; no proof credit | `4c096ee01069b40bc01618b307a5d97670151e959c3e7dcbd3cfe58b3dac73c9` |
| `b03-1` | empirical 180 s timeout on closed input elaboration; no proof credit | `7548ad378985bbf8bf3dbf4b04d30209c7fa62fb4054d57a41f6d62e258ff7ee` |
| `b05-1` | exit 0 with Error: direct FixedMaps import missing | `e051a5cc3c91a36f4ce208d50e0f858d143a5d297088d6217a92b72d34e7a95f` |
| `b06-1` | exit 0 with Error: direct Coeffects import missing | `a6958c7c36b08027fec638bc6df49102f74faadf1696bea0d48adf59097f24b2` |

No dependency rebuild, refresh, unsafe proof, inherited exhausted retry, or unmonitored native. The RSS/timer stops above earned no credit.

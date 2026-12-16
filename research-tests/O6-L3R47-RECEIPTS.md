# L3R47 — receipt index

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/l3r47/`. Source `483f20dc2b647d0f0d99e94948f8ff9b260dde66` → `3a83a41ef73864b87e30d3b94551113d29138d1e`; full-index diff SHA-256 `d22eced3257047536a737a43cbe88a1cc6a3bc1133c54b45d1578ead7e5308a5`.

Proof natives 2026-12-16T00:27:46.558033+00:00–2026-12-16T00:39:16.156751+00:00 (29 starts, 22 binds). D 2026-12-16T00:39:42.658079+00:00–2026-12-16T00:39:50.415905+00:00 (22 light, maximum four concurrent). Separate package/207 2026-12-16T00:40:07.495791+00:00–2026-12-16T00:40:25.160487+00:00.

| Raw artifact | SHA-256 | Scope |
|---|---|---|
| `ENTRY.md` | `a78e2e0c4489d04c59bd136263be6d8b27b5f101ded1037d5412ec039e3cf205` | Prior verdict, entry and shift times |
| `PRIOR-REVIEW.md` | `a7db8ed62118ea97c198cc73ba7c4c1a75c3240ecd39490a2963556154a01986` | Independent L3R46 ACCEPT; no P2 |
| `SOURCE-IDENTITY.json` | `8c272141a34e2952d55ca56a8897792a2f833065f01cecabe16122c787ac954b` | Exact Git source range and targets |
| `SOURCE.full-index.diff` | `d22eced3257047536a737a43cbe88a1cc6a3bc1133c54b45d1578ead7e5308a5` | Complete source-only diff |
| `SOURCE-CLOSURE.json` | `49a8904bae3193ad4bdc9baaf529019a104b97782e7004b332bfd6bdc093bd5a` | 293 import-closure Git blobs and per-target reachability |
| `TERM-PATH.md` | `c8a9e5f2216c99d8be5adc0fa750b7283543bf4748bbb895630d90e4f89a91a9` | Source readback; protected-term checks |
| `A-SEEDED.json` | `5907a035dfc574647041da659180da58b40f9fc399767413a551c0aaefe47b43` | A preread seeds incl CP4SupportSolution mtime and prior pin |
| `B-SEEDED.json` | `b4fb993f81b357a4d23cc48d32a7bcaa4c4a116b96ee87d757176e64556a5174` | B preread support/Active readback seeds |
| `PROOF-INDEX.json` | `6c949bd3648504a8d3cf90687f12666dfe0b2553389ea6d82ff68911778c95b3` | All 29 receipts and 22 fresh successful bind logs |
| `D-PLAN.txt` | `64f0f825434066fc9a2e31852f6773419eaf20275f754514ef44f03d7d4d6164` | Exact incremental target order |
| `D-PRECHECK.json` | `c72f78f2c73466f434536d77f790de1dcab60105d514dd81daed6e1bbd816ba6` | Independent ready frontiers and light guard classification |
| `D-OVERLAPS.json` | `1f29cacb25dc6f4a27d69092da73940ffce5e4d2e70c431e6c1d9f1ed234e045` | Actual overlap times and transitive independence |
| `VALIDATION-INDEX.json` | `41b5d390f3d85933a83b9329302ba0cc545ef593543b6eb11f201ad2d08aa1c6` | All 22 D receipts and separate package/207 |
| `FINAL-SOURCE-GATE.log` | `10b196fd4719883247fa7265939b86223aadd38f7ffaaae003469eccb5d01549` | Clean source, unchanged production, freeze and census |
| `FINAL-VERIFY.log` | `cc83c49d45e379c3e5daea6dcd155a710223a97c8cf84ddf65dc3c61d18fa7a5` | Final verify.py --since PASS |
| `PROOF-PINS-VERIFIED.log` | `b0e91e86e83e4852eeac5054233d10e831038e17560a8ee63824c09617a5e281` | 22 proof pins verified after D |

| Exact check | Credited proof receipt | SHA-256 |
|---|---|---|
| `CP5L3R47InstalledScanHit` | `a01-3/CP5L3R47InstalledScanHit/receipt.json` | `a153a239d7eda2069898f83a8ffda2e7d9794f7ff8cc6e26f7d62b114cf0684a` |
| `CP5L3R47OriginalPairwiseProvision` | `a02-2/CP5L3R47OriginalPairwiseProvision/receipt.json` | `cc12c69c26c0385ddac37df0f4a75ef80b87325a3e4c05f7c55534ca41494676` |
| `CP5L3R47InstalledDeclares` | `a03-1/CP5L3R47InstalledDeclares/receipt.json` | `ac644f3fd8cf01a0ad60b397f47be26fd395b1bd95f6bb3eb055b2a3bbeeb827` |
| `CP5L3R47SelectedInstalled` | `a04-2/CP5L3R47SelectedInstalled/receipt.json` | `8c92d587e640f45e5a6c8e3afff4ca1c0d7c5a580a3a4ac7c3ece5f4171c5498` |
| `CP5L3R47ProviderOfInstalled` | `a05-1/CP5L3R47ProviderOfInstalled/receipt.json` | `3129625b261c82c3cc40638a346e0ffc5ab03fa41a83ce36e6095571da6a89fc` |
| `CP5L3R47ActiveNotVestigial` | `b01-2/CP5L3R47ActiveNotVestigial/receipt.json` | `09b34c47bb31fbb6ab149cf3e15c335079eb907dbb790cad2a69282312c28a90` |
| `CP5L3R47ActiveAtLookup` | `b02-1/CP5L3R47ActiveAtLookup/receipt.json` | `047195aa88502f851c29209051c664de76d201dd3f033d9539fb4459e13c0955` |
| `CP5L3R47ReachedProviderOfDeclared` | `b03-2/CP5L3R47ReachedProviderOfDeclared/receipt.json` | `6727f74f3bd847e9a86598b72ea3e73a3808fb96970f831f0388e1ff49bc4e1d` |
| `CP5L3R47ProviderForward` | `b04-1/CP5L3R47ProviderForward/receipt.json` | `3b5b1adde6b520f80aaffc940709aec9a406d203e5cdf8db9cce5811101ac2ac` |
| `CP5L3R47ProviderBackward` | `b05-1/CP5L3R47ProviderBackward/receipt.json` | `c24cf7b8a38fc99452606962ffb9001a1ad9140f4a881aef30bc12a98e9cc201` |
| `CP5L3R47ProviderSelectionEquality` | `b06-1/CP5L3R47ProviderSelectionEquality/receipt.json` | `8c3bf5aa15425037101494490c1ce781aedaf059a2e8009b3f42029231b1323b` |
| `CP5L3R47OriginalProviderAgreement` | `b07-1/CP5L3R47OriginalProviderAgreement/receipt.json` | `6ede3a09d1f1cc22372e5cdb368a0d394a3f9fdf8f848497c675537b484253a6` |
| `CP5L3R47RenameView` | `c01-1/CP5L3R47RenameView/receipt.json` | `7fcf1b40df904102f3e3f94b1fc644f79289b2ddb9576274657dd0e05cc0200c` |
| `CP5L3R47RenameViewPrepend` | `c02-1/CP5L3R47RenameViewPrepend/receipt.json` | `1a8bfe3c107733ca2372d6c3f540cbd0a08a99b2cc136a9edf7147e505045e23` |
| `CP5L3R47ResolveViewAgreement` | `c03-2/CP5L3R47ResolveViewAgreement/receipt.json` | `67621778e056b6c2b2e5e97715675f68ef43da720d4b16674ce37e9c49c45043` |
| `CP5L3R47RenameViewProviders` | `c04-1/CP5L3R47RenameViewProviders/receipt.json` | `acbca40e4a5229cad162c6ea7e88405776ef14e44bbd184b3d482b04d81b0682` |
| `CP5L3R47TargetViewAgreement` | `c05-1/CP5L3R47TargetViewAgreement/receipt.json` | `513838ba03974d35fb0c5f9577eed7cad1388b78850bce51d5d3b513aee4c7cc` |
| `CP5L3R47ViewRelatedAtHits` | `c06-1/CP5L3R47ViewRelatedAtHits/receipt.json` | `de40394325e112276829d2f15576e9a050b43dfd61c54f88bab0f93899d878ad` |
| `CP5L3R47OrdinaryTargetProviderField` | `c07-1/CP5L3R47OrdinaryTargetProviderField/receipt.json` | `3d964352fa31c9c7d6f01ba1df5788fdb25d8968c6df4ede7ae966f0f2d5c2b6` |
| `CP5L3R47OriginalTargetProviderField` | `c08-1/CP5L3R47OriginalTargetProviderField/receipt.json` | `e55bba3145ec98d0600a25a44308d342ddb21abf9be972be65a0a248243cb49a` |
| `CP5L3R47OrdinaryAccumulatorField` | `c09-1/CP5L3R47OrdinaryAccumulatorField/receipt.json` | `fdbe849380594b8e8f105c6072b00384fbf1d1b3a095be71161115b6413031a0` |
| `CP5L3R47OriginalQuietGapFactor` | `c10-1/CP5L3R47OriginalQuietGapFactor/receipt.json` | `4c39cd455dd50ee3d0952df2f7c4df732ff98f6ace1df1d72c04998ef9117801` |
| `dgamma` | `PACKAGE/dgamma/receipt.json` | `a74da8d88031ee47063a7e589ec7e502c54e9cb65a1037af99dbde892a6b7380` |

Largest proof peak 352,403,456 B; largest D peak 350,797,824 B; largest recorded D live peak sum 775,831,552 B across the run. The separate package peak was 1,029,292,032 B, exit 0 with both streams empty. No heavy native, dependency rebuild, cache refresh, or repeat of a valid D. Receipts pin source/TTC or seeded package inputs, logs, peak RSS and exit; stdout, stderr and RSS traces remain raw.

Uncredited: A01-1/2 (ambiguous helper-local conditional type; third attempt uses observed guard and exact scan), A02-1 (explicit state/registry type indices), A04-1 (dependent `valueFromProvider` case family; exact value equation used in A04-2), B01-1 (missing direct defining import of `justInjective`), B03-1 (`total` reserved binder), C03-1 (explicit `resolveView` registry indices). A01 passed on attempt 3; no exhausted seam. Failed proof receipts do not bind source.

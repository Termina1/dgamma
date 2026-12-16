# L3R53 — receipt index

Raw root `/Volumes/Anvil/Work/dgamma-raw/l3r53/` (also under `/Users/vyacheslavshebanov/Work/dgamma-raw/l3r53/`). Base `a184903c15df7735bcc997611571b3c55187d115` → source `c2e811396d5b37731417aa99789a5c33525972cb`; exact full-index diff SHA-256 `5c1fb6437c75163b5d58b9f52b88b0dc0bbb0d4c9df9f87b47a5c68ea2f3a0a4`.

Proof 2026-12-16T03:11:20.759893+00:00–2026-12-16T03:28:47.980297+00:00. D 2026-12-16T03:29:52.038700+00:00–2026-12-16T03:30:02.525847+00:00 (45 pairwise import-independent actual overlaps, max 4 live). Separate quiet package/207 2026-12-16T03:30:02.864221+00:00–2026-12-16T03:30:20.075749+00:00. Proof peak 445,956,096 B; D peak 445,677,568 B, recorded monitor `livePeakSum` 837,287,936 B, conservative summed per-native peaks for actual live sets ≤1,312,096,256 B; package peak 1,029,275,648 B. All light guard 18 GiB, validation in budget.

| Raw artifact | SHA-256 | Scope |
|---|---|---|
| `START.md` | `cd6f9476359fe1ffbc7731d500d41ef4496979375b9dbef0c8dca2551eb9533d` | House handoff, times and clean base |
| `L3R52-REVIEW-READBACK.md` | `ea2f5790875529aae94ba2422f4adb68fabf50509d274478049fe4057533c5b8` | Prior regular ACCEPT; no P2 |
| `SOURCE.full-index.diff` | `5c1fb6437c75163b5d58b9f52b88b0dc0bbb0d4c9df9f87b47a5c68ea2f3a0a4` | Exact source-only Git diff |
| `SOURCE-IDENTITY.json` | `4a841e9ddf727ad2aa21dfb61f9db2083bbf594595df8d5c0e5135d7b345da7f` | Target SHA/blob pins and commits |
| `SOURCE-CLOSURE.json` | `3d27d47bcce1089c75a5fd45243d5ed97d438fe30a7c0b8c3285720b9db0157c` | 378 Git-pinned sources; no protected module or deletion theorem token |
| `TERM-PATH.md` | `9fae82afe01fac34ac5d3c52e8d85b0f8a63d77c475a5875879f2f583f61e02b` | Source-level provenance readback, not an elaborated trace |
| `RESIDUAL.md` | `f5247cb6ee5c09c0cbe2c56f334599647262e4a2bb26f47c41013f5c8c0b61d9` | Exact unproved observations and limits |
| `B03-STOP.md` | `d65d3e15bd936eb2890ab461324e1d4a18a6e79c8fc48e5fdf244636b11f1927` | Exhaustion and reverted scope |
| `D-PLAN.txt` | `c93d006bd23177e85a9f23289aec9b3c0d94fd904e26ab9e7468e59215bdfd04` | Exact changed and reverse-dependent closure |
| `D-PRECHECK.json` | `b80efc86fcb5e68076ce576b6554aa68801e7862281a18aaa1433758947ac119` | Independent group preflight and seed availability |
| `D-OVERLAPS.json` | `3a6c28cf9212971d92227964d8884d72457da9a31a52827f8d7125b784fdc983` | Actual overlap independence and RSS bounds |
| `PROOF-INDEX.json` | `5a1abb9480ac8fbd93db8e1e40c7cd0911fe55d767ee5be69444eaaccb5d3814` | All 31 native proof and 22 guarded bind receipt references |
| `VALIDATION-INDEX.json` | `604c4c20c19b37598f49c4c73159bc8441bda8b8de7d65b47236498efac924d4` | All D22 and quiet package/207 receipt references |
| `COUNTS.json` | `b9e2b76014f1f5d9bb4a0357bacbe69c4c3b5319a110b93d055a7298a3eee917` | Exact times, count and resource readback |
| `FINAL-SOURCE-GATE.log` | `d948f52faba94279480467c4b3c6be33cdd3b759356ac461edb37f5292510252` | Clean source and protected invariants |
| `FINAL-VERIFY.log` | `7c15a6fb89e9b1959280ee36f6fa06d359f87180cda493973807ce540ebfcc41` | verify.py --since confirmation |
| `PROOF-PINS-VERIFIED.log` | `97ceaa051e7b37990b61c3a09d092b921ead8610600a91a4b723c7867611cb04` | All 22 proof pins reverified after D |

| Unit | Target | Guarded proof receipt | SHA-256 |
|---|---|---|---|
| `a01-1` | `CP5L3R53OwnedProviderRead` | `a01-1/CP5L3R53OwnedProviderRead/receipt.json` | `805150f103806ba9831f6ddb64bb5e65a5bf0b823e7c5bb842e8993a1b1e443d` |
| `a02-1` | `CP5L3R53QuietActiveProvider` | `a02-1/CP5L3R53QuietActiveProvider/receipt.json` | `eae43b5e2b1a01c6eb89e0f4cd3c7779470390faa223b1d951b2779f8529ad24` |
| `a03-2` | `CP5L3R53DemandInstallation` | `a03-2/CP5L3R53DemandInstallation/receipt.json` | `4e6efaef0b306e35a870932b6ee4dd0ad49d0a795d715067f9721678c1ce3aab` |
| `b01-3` | `CP5L3R53OwnTableFrame` | `b01-3/CP5L3R53OwnTableFrame/receipt.json` | `766aa7cdaad33c61eee4bc3be5da35b46b1c518082b1461b10a22a7b86077834` |
| `b02-1` | `CP5L3R53EmptySpineTable` | `b02-1/CP5L3R53EmptySpineTable/receipt.json` | `59b84c90162be7c4fa5eed0b4742c9792ee4063a5467e8925f0b7f7407328b59` |
| `b04-2` | `CP5L3R53InstalledCutCapability` | `b04-2/CP5L3R53InstalledCutCapability/receipt.json` | `44bc2161c8dbcf2b163ff23c88715a97b976421f175d884b0f86ae8adbff16bb` |
| `b05-2` | `CP5L3R53OwnTableRun` | `b05-2/CP5L3R53OwnTableRun/receipt.json` | `7eb8216e83a2e3982468d66915f6abec9c40182cd97088d1b86f8964ee731b6c` |
| `b06-2` | `CP5L3R53ReadOwnTableRun` | `b06-2/CP5L3R53ReadOwnTableRun/receipt.json` | `21ea82b782a6d10f54daf47fe3611dfd28470a4e8ab79b07c95e56f6f477c405` |
| `b07-1` | `CP5L3R53OriginalOwnTableRun` | `b07-1/CP5L3R53OriginalOwnTableRun/receipt.json` | `6491781fd24a53dd3c9925455f6db56393e386c601e4b34df28f67f952b7e7dd` |
| `b08-1` | `CP5L3R53EvaluateOwnTable` | `b08-1/CP5L3R53EvaluateOwnTable/receipt.json` | `157bef6fdee2f87f826a2d1893f1ece5a0f5bef0c3aa138086f8cf872d1043a0` |
| `b09-1` | `CP5L3R53OwnTableEvalReadback` | `b09-1/CP5L3R53OwnTableEvalReadback/receipt.json` | `48a710f5a1cdf2241caffc2ee3f47c9ddfb33872e0230f8856a32999b69b4564` |
| `b10-1` | `CP5L3R53InstalledPayloadReadback` | `b10-1/CP5L3R53InstalledPayloadReadback/receipt.json` | `8421be1a2ab4e8b356ecbf40f17f243b0cf0d43f825bdc262aa552db9d99e498` |
| `c01-1` | `CP5L3R53OwnTableObservation` | `c01-1/CP5L3R53OwnTableObservation/receipt.json` | `77bc378d6e788d94da9b3131aca98c4ebe3d4095918a618580bd6ee76328ffc7` |
| `c02-1` | `CP5L3R53OwnTableRunAgreement` | `c02-1/CP5L3R53OwnTableRunAgreement/receipt.json` | `f215b5659816c7e1750ab38cbccee6abbc0f778f63d47384da564852fbf46994` |
| `c03-1` | `CP5L3R53OwnTableFromEntries` | `c03-1/CP5L3R53OwnTableFromEntries/receipt.json` | `1bfee2ce5ed34a83661de074fd6f5ffb4a0893adf50bee23f96e0a904d43ea1a` |
| `c04-1` | `CP5L3R53OwnTableLocalInputs` | `c04-1/CP5L3R53OwnTableLocalInputs/receipt.json` | `9474c99a1a1642b4402856e4241120558cdfb6355a7c2d697b8b0df6175c830e` |
| `c05-1` | `CP5L3R53LowerLocalInputs` | `c05-1/CP5L3R53LowerLocalInputs/receipt.json` | `271f6cfe220ac61e80db55792d3fd553e60230031cc438f0c313bf693cb9fd13` |
| `c06-1` | `CP5L3R53RankedOwnTable` | `c06-1/CP5L3R53RankedOwnTable/receipt.json` | `7f1b3518e688381d26d38535709ef64e311cac85170f8877093bdfd6d79877bf` |
| `c07-1` | `CP5L3R53RankedEndpointPayloads` | `c07-1/CP5L3R53RankedEndpointPayloads/receipt.json` | `9d5a7f65f64474c6c577ac572e72356a80f67ad70b4ebb42e03fcc99fcedf615` |
| `c08-1` | `CP5L3R53RankedBoundaryCapability` | `c08-1/CP5L3R53RankedBoundaryCapability/receipt.json` | `ef8da16ef43381c9a0bbb47eba5dd43b856bfffeb6175a96da0b5e2e0527a4ce` |
| `c09-1` | `CP5L3R53RankZeroDependencies` | `c09-1/CP5L3R53RankZeroDependencies/receipt.json` | `6f31d0d8a638e70116bdf5f82defcb262918a813c180e746e0e7f8e56aef9838` |
| `c10-1` | `CP5L3R53NoDependencyBoundary` | `c10-1/CP5L3R53NoDependencyBoundary/receipt.json` | `bb3f75cf84047a5712909ec96229c332eea1807532b79ceec9f96033bbbe3810` |
| Package | `dgamma` | `PACKAGE/dgamma/receipt.json` | `d19abb1b50b70a1f054846bd042114b836eb5974c6fdfb788391741886ba7ea2` |

Uncredited diagnostics: A03-1 binder collided with `installed`; B01-1 missing defining import, B01-2 `MkFiber` alias conversion; B03-1 missing direct CP3 projection, B03-2 stuck dependent terminal getter, B03-3 aligned edge binder LHS, exhausted/reverted; B04-1 wrong projection spelling; B05-1 doc comment placement; B06-1 unsolved explicit program index. No retry of inherited exhausted or parked routes; no dependency rebuild or cache refresh, and no FULL. All successful checks built only their own target; package had zero `Building`, empty output and the same 207 seed pins as L3R52. Admin evidence reader's compiler-free nonstart and retry are noted separately in raw.

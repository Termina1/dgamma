# L3R52 — receipt index

Raw root `/Volumes/Anvil/Work/dgamma-raw/l3r52/`. Base `9b7368468ac2520d5c49c73bed125c01fa335f8d` → source `aa407495db1959e05ae7bdb425a8e9f2d6f89121`; full-index source diff SHA-256 `a91eba43094f8177a56bd3669bfaccf59dc74e20fdc35f600d5c25953618e50b`.

Proof 2026-12-16T02:43:12.170092+00:00–2026-12-16T03:03:13.095713+00:00. D 2026-12-16T03:04:27.228388+00:00–2026-12-16T03:04:38.246870+00:00 (73 independent overlap pairs, max 4 live). Separate quiet package/207 2026-12-16T03:04:38.608127+00:00–2026-12-16T03:04:56.808163+00:00. Peak proof 430,374,912 B, peak D 435,372,032 B, Recorded monitor livePeakSum 927,744,000 B, package peak 1,029,275,648 B.

| Raw artifact | SHA-256 | Scope |
|---|---|---|
| `START.md` | `6b2ac153ad4fba01b088cf3599ec1fd2d8e85d7cd278db2bd59b5b70bc3660be` | L3R51 acceptance and recorded shift times |
| `SOURCE.full-index.diff` | `a91eba43094f8177a56bd3669bfaccf59dc74e20fdc35f600d5c25953618e50b` | Exact source-only diff |
| `SOURCE-IDENTITY.json` | `d3d75ce8c634b3fc92ddcb647b48464b27871422360e91568034b48e4881e2dd` | Source SHA/blob pins, Git range and tree |
| `SOURCE-CLOSURE.json` | `e627148ab5a2a6b9cf027c3776f16bd548b369d9b985880656be79ec83ab8570` | 331 Git-pinned transitive sources; no protected module or deletion theorem token |
| `TERM-PATH.md` | `ff9f4f4c15df4ada5f624dc1549d72470f97dafe1c4245f5973ef3f591131606` | Source-level term dependency readback |
| `RESIDUAL.md` | `bb013d50ea670db4b708fad2d5f6d575e9ef9dfa451d935472ba65057126ca95` | Exact cross-original residue, own-table versus ambient separation |
| `A-SEEDED.txt` | `0902887c293a72620aed8ccc21d51eca2f8a91a0d2e16d30b0693d567dac4c89` | Opening and provider proof seed availability |
| `B-SEEDED.txt` | `7ac19e8be9a0aa0545d70a1e95ac8afecd476f3f4b9febf9428883f5410877fe` | Retained-span and projection imports seeded |
| `C-SEEDED.txt` | `7adf585e796d0effcd5b8a0ad03c885c3cb1bed187eb3d45a31f3eb156a6f843` | R47, rank support and CP4SupportSolution seed availability |
| `D-PLAN.txt` | `4aaac639cdafbc8b3855ecfbd1ba46166c5004c547396ec477713ad8b4e1b811` | Exact changed + transitive-dependent closure |
| `D-PRECHECK.json` | `1342d078554da8a529039a43e64f8e9f25db9b5515470bc0d208046dba2ac452` | Pre-launch independence graph and TTC availability |
| `D-OVERLAPS.json` | `35fc68b2f99651a174dcab25f47546bc2b3bf19f30739a5f741b9acab5826b2b` | Measured independent overlaps and live maxima |
| `PROOF-INDEX.json` | `6bb3b71c8c83c16ef2dc2e49f870995539b47bc03b9caabeaa7bc54437e4a471` | All 42 proof receipts and 29 guarded bind logs |
| `VALIDATION-INDEX.json` | `fca6f9499a748bf39525bd9b07b23614b9b14a03777dbe7996ad3b1ae80f9e2d` | D29 and separate quiet package/207 receipts |
| `COUNTS.json` | `45c30dd7fd0c91ac71d29284529a97887f09ef5cbe083e5f76a7faadb2e51798` | Counts, peaks, guard and intervals |
| `FINAL-SOURCE-GATE.log` | `a5e9db754703aa807854361ba95500ffe873dc20b72a1fe16c905764af0011e6` | Clean source and protected invariants |
| `FINAL-VERIFY.log` | `7a9d8da6fd53b311b8773fb6ab2938caed8f19c73b0cd7b2be8b90ec945a69a9` | verify.py --since confirmation |
| `PROOF-PINS-VERIFIED.log` | `076bacb8720d62008aa1e466cc4912fe1e63614c7d89610242a5e5b160c7d30f` | The 29 proof pins rechecked after D |

| Unit | Target | Guarded proof receipt | SHA-256 |
|---|---|---|---|
| `a01-2` | `CP5L3R52OpenedAligned` | `a01-2/CP5L3R52OpenedAligned/receipt.json` | `33a455482898571e5e8efe25457b3e8883bd852f0d4a448675c575642c6332a5` |
| `a02-2` | `CP5L3R52CommittedValidity` | `a02-2/CP5L3R52CommittedValidity/receipt.json` | `a4c87d62d37d33b5aadf193da14fd363ce87dfc23bdd0dc8934745eb0bd62c98` |
| `a03-1` | `CP5L3R52InstalledPayload` | `a03-1/CP5L3R52InstalledPayload/receipt.json` | `440e577cb71dd5e2eb3f6294c8a83af61df4a312449272e014d1a99a936ac6df` |
| `a04-1` | `CP5L3R52OriginalPayload` | `a04-1/CP5L3R52OriginalPayload/receipt.json` | `51f6f6a48153e3bb347dcc3f1e002f06bffb7e12767193154b34160aaef02a23` |
| `b01-1` | `CP5L3R52PayloadAtCut` | `b01-1/CP5L3R52PayloadAtCut/receipt.json` | `cc09e11fa4bddf82d424e979641b199a5a874f8056c9192a68f021bb114e6a4e` |
| `b02-1` | `CP5L3R52CancelPhysicalPrefix` | `b02-1/CP5L3R52CancelPhysicalPrefix/receipt.json` | `8702d25928dc55cf2fc5a038c15ee7fec246761d2208dbb773c15b7894079964` |
| `b03-1` | `CP5L3R52BoundaryTail` | `b03-1/CP5L3R52BoundaryTail/receipt.json` | `582015b6a82a237cb7fbbc36c57fdbd62ff433ab3186e8ccbcb919ea00cc2fc6` |
| `b04-1` | `CP5L3R52BoundaryKey` | `b04-1/CP5L3R52BoundaryKey/receipt.json` | `152f88b12cab4ed8054fc58a914e2053882913dead244a1bc743ba8db201a79a` |
| `b05-1` | `CP5L3R52ViewProviderAt` | `b05-1/CP5L3R52ViewProviderAt/receipt.json` | `3fc8081c9fb2a390c3d686b126c8c4891e59f071cd12c79ca92241a591265834` |
| `b06-2` | `CP5L3R52ViewLookupAt` | `b06-2/CP5L3R52ViewLookupAt/receipt.json` | `3582d93573f2a8d023618db6fd920a87f301141d4d6935b718f8b9a888ef0a66` |
| `b07-2` | `CP5L3R52ResolveSuccessfulEntries` | `b07-2/CP5L3R52ResolveSuccessfulEntries/receipt.json` | `b5a3dade217cf523d13387babe56b69d8e7098ce8f88bcc78b3923e5597fec2f` |
| `b08-2` | `CP5L3R52BoundaryCapability` | `b08-2/CP5L3R52BoundaryCapability/receipt.json` | `61976dbc30a63b1def68cdfeb9461cacc4c207b7355f489d9ccab18a9a7b6862` |
| `b09-1` | `CP5L3R52BoundaryCommitted` | `b09-1/CP5L3R52BoundaryCommitted/receipt.json` | `3e95bde679d83aee6844234aa3a795fc73667221a144548e71e97f59a0069569` |
| `b10-1` | `CP5L3R52BoundaryValidity` | `b10-1/CP5L3R52BoundaryValidity/receipt.json` | `74a648f0fabf9ac304f7a5c98de79d0ae8eba4cc15ee00f9f55589c2de7ec422` |
| `c01-1` | `CP5L3R52QuietStableActive` | `c01-1/CP5L3R52QuietStableActive/receipt.json` | `b4a58311d38a66d4e5b6d530ae776c7d62334856a7c64c26e142d223b0da453a` |
| `c02-2` | `CP5L3R52QuietProviderSelection` | `c02-2/CP5L3R52QuietProviderSelection/receipt.json` | `6348e790c7c14d34f0da773c92a841931d8d88a02a38e216d8184ff616f2bcf6` |
| `c03-1` | `CP5L3R52OriginalEndpointProvider` | `c03-1/CP5L3R52OriginalEndpointProvider/receipt.json` | `5b0677d38dc1219ba2a3f274df75bd129f452157ccb4c5776bff9c5933a8f64c` |
| `c04-1` | `CP5L3R52MappedProviderReads` | `c04-1/CP5L3R52MappedProviderReads/receipt.json` | `0785f651acf236d82818f60341b05e411a55d3d7e2acacc7ccb87bd3d1d6df63` |
| `c05-3` | `CP5L3R52MappedScanHit` | `c05-3/CP5L3R52MappedScanHit/receipt.json` | `0300b18930986f3c756707e658dc440d91ce470f2a7ac6d6fdce9dfc9ae48f02` |
| `c06-1` | `CP5L3R52OriginalMappedProvider` | `c06-1/CP5L3R52OriginalMappedProvider/receipt.json` | `8c3a29246b7c3f9ec59d9b53ee5044ed01f5bc238549f96172aaec885d46327f` |
| `c07-3` | `CP5L3R52ReachedPrecedenceRank` | `c07-3/CP5L3R52ReachedPrecedenceRank/receipt.json` | `72c98184e8d78d0e7902e973349339a1a05ab70144716f843712c323b64ec210` |
| `c08-1` | `CP5L3R52MappedProviderRanks` | `c08-1/CP5L3R52MappedProviderRanks/receipt.json` | `41d697ad4b55d5076d26749cfbd36bad715a3e96af8f197b078a20ea37996d2e` |
| `c09-1` | `CP5L3R52RequiredProviderPayloads` | `c09-1/CP5L3R52RequiredProviderPayloads/receipt.json` | `7a39839a3e320f37b50ca534f56ce2591a69ab3a2201ae56ec4a0c8c5a5e6d1b` |
| `c10-1` | `CP5L3R52CapabilityEntry` | `c10-1/CP5L3R52CapabilityEntry/receipt.json` | `81777fa8241c5abb36b3d0bc28ac6a81296760327ec1aa6c7921b1d2c563d32c` |
| `c11-3` | `CP5L3R52ResolveEntryReadback` | `c11-3/CP5L3R52ResolveEntryReadback/receipt.json` | `7eb837643c14f2e71416484f13342920254faedefd6c2f0da3115a6921e5da51` |
| `c12-2` | `CP5L3R52EndpointPayloadCriterion` | `c12-2/CP5L3R52EndpointPayloadCriterion/receipt.json` | `f975dbabd65eb56ded75339e4c6c3c2c90fa7117bf60793e1cb555dd3b2c4aee` |
| `c13-1` | `CP5L3R52BoundaryCapabilityAgreement` | `c13-1/CP5L3R52BoundaryCapabilityAgreement/receipt.json` | `f4bb9031602cd8b8dc7c9ac8b8eaa82bdc8b72435e962d48e133e014bfcd704e` |
| `c14-1` | `CP5L3R52OriginalBoundaryPayloadCriterion` | `c14-1/CP5L3R52OriginalBoundaryPayloadCriterion/receipt.json` | `2b6d0f06df72e938c3c1861fc91825fa40d499abea3ce9b52e86cf8345557ffa` |
| `c15-1` | `CP5L3R52OriginalRankedProvider` | `c15-1/CP5L3R52OriginalRankedProvider/receipt.json` | `333b466ae6c94106f92fa2429e47e0bf213d5baab3c2244cce02b8b502204e63` |
| Package | `dgamma` | `PACKAGE/dgamma/receipt.json` | `26b0ffb4bc01849770354c8b0ba80171ad4799aaa411f68632d582dbc3b79a1a` |

Uncredited diagnostics: A01-1 repeated indexed pattern, A02-1 implicit resolver types, B06-1 unnamed tail index, B07-1 resolver types, B08-1 missing defining imports, C02-1 incorrect rewrite direction/goal, C05-1/2 missing defining import, C07-1/2 explicit argument order, C11-1/2 stuck resolver observation before separate consumed head cases, C12-1 missing defining import. Every micro-unit bound within three attempts; no exhausted, superseded or reopened route, cache refresh, dependency rebuild, or FULL validation. D built only its own targets; package output was empty with 207 seed pins identical to L3R51.

# L3R55 — receipt index

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/l3r55/`. Base `d09d8454c7c0025e3ae5ad26e3bd6f19beca1401` → source `953bdf2eef825b40c67aed944e06d4205f64e29b`; exact full-index diff SHA-256 `5814c843b7888569b1a9a80dcd6cfc694bbc758bf6a76897d931f95e661c9f37`.

Proof 2026-12-16T03:56:56.376619+00:00–2026-12-16T04:05:39.925392+00:00; D 2026-12-16T04:06:02.772902+00:00–2026-12-16T04:06:10.118222+00:00; separate package 2026-12-16T04:06:16.400897+00:00–2026-12-16T04:06:34.432838+00:00. All guard 18 GiB. Proof peak 355,975,168 B; D peak 360,579,072 B, monitor sampled live peak sum 761,692,160 B, conservative summed per-native peaks for actual live sets ≤1,115,242,496 B (22 independent overlaps, max 4 live); package peak 1,029,259,264 B.

| Raw artifact | SHA-256 | Scope |
|---|---|---|
| `ENTRY.md` | `d8f906ec9907ca5e10a098c797bff4597e61077cd74af70439854aff1d96f067` | Prior verdict, entry and additive P2s |
| `SOURCE.full-index.diff` | `5814c843b7888569b1a9a80dcd6cfc694bbc758bf6a76897d931f95e661c9f37` | Exact source-only Git diff |
| `SOURCE-IDENTITY.json` | `562b66264c44254a0ff49ddc1de5ffc654e54fca405da3967a07095250b47726` | Source SHA/blob/commit pins |
| `SOURCE-CLOSURE.json` | `b12fd5f043a9f5cbe048cbf9d57d902dc7bd3681c9aadb0e708451d197a4119c` | 342 Git-pinned transitive repository sources |
| `TERM-CLOSURE.json` | `4e94c0606acc5ceb27b329285dce18f243b8bd0dc66b9f53f88b9097c3bacb2d` | 329 inherited sources with seeded TTC presence/freshness observed |
| `C-TERM-CLOSURE.json` | `d6d6a02591938be14ecb63ee1da642932c47fafc781ffe555ff7abb1cea4f6c2` | 99 inherited sources in the R53 empty-capability path, seeded |
| `TERM-PATH.md` | `514887d9279b7b4ac46a7d0659d481084a5f9bc2db7881425bbba7bc15b776cd` | Source-level term provenance and scope |
| `RESIDUAL.md` | `5866e972af4032f514925c6bfce1f4bb7a388cb7e7e1b4dce5d2153a2a5fc7a5` | Exact limits and remaining obligations |
| `D-PLAN.txt` | `24381c43d529b105ca3693c28a8aa703c7a73902feffc12b397819dc533e01a5` | Exact changed + transitive-dependent closure |
| `D-PRECHECK.json` | `e81dc08a75f3053494b9f73d03d9267cd8868241b6abe4c97fadd8b9a58664e7` | Initial target/group/disk and predecessor preflight |
| `D-OVERLAPS.json` | `fd944e2a9ad2832dc49ecc7d005ed4de1d5f13d38dd1d2d4935a60a44a014978` | Actual pairwise-import-independent validation overlaps |
| `PROOF-INDEX.json` | `ede1834a97e69aac4adedf400938162df151a022473744e4a1d2fcac42fa49f1` | All 19 proof receipts and 15 commit bindings |
| `VALIDATION-INDEX.json` | `fa920ae8500f8293e84010bf0c91578d68f6bc5daf46b7ecf3bc981bff54b8bd` | D15 and seeded package receipts |
| `COUNTS.json` | `bc73da436fb9e0d6ce982c023b62ca2100d35e8225c9cdc77fb8a10e20c02a76` | Time/RSS and qualification counts |
| `FINAL-SOURCE-GATE.log` | `1c984f8d7ddda2c0fb9ddd5e781834aee966850e1517e807755eae8585c4e816` | Clean source, unchanged production/freeze/census |
| `FINAL-VERIFY.log` | `173158d22b762b4965215361a35dc04e743d19609c4e64f47e8fd2cb95db7a7e` | verify.py --since confirmation |
| `PROOF-PINS-VERIFIED.log` | `47f7efd851bbfa5d46221746abeaa88e8de7dad2c24704b2f92c73e61eb06417` | All 15 proof source/TTC pins reverified after D |

| Unit | Target | Guarded receipt | SHA-256 |
|---|---|---|---|
| `a01-1` | `CP5L3R55StageUnavailable` | `a01-1/CP5L3R55StageUnavailable/receipt.json` | `00d26105769b5f61ec901b7e38084a60d8a009791d26d99f849471189189f184` |
| `a02-1` | `CP5L3R55AgreementUnavailable` | `a02-1/CP5L3R55AgreementUnavailable/receipt.json` | `64af4fabf2cb845134f031c707a61e1728f36260fea83ae15a261d9ede60b66a` |
| `a03-1` | `CP5L3R55LocatedUnavailable` | `a03-1/CP5L3R55LocatedUnavailable/receipt.json` | `6e5dc4eb89f04a8bf1ba7a6db98638867a8536fb268101074c1f3264f3c6cc90` |
| `a04-1` | `CP5L3R55ForeignUnavailable` | `a04-1/CP5L3R55ForeignUnavailable/receipt.json` | `94cc77919b1c1fdf2253eab4bd48458a746f1d46f1c87e909c9357aaa91b884c` |
| `a05-1` | `CP5L3R55ProjectedOtherEntries` | `a05-1/CP5L3R55ProjectedOtherEntries/receipt.json` | `5539ef932270421f3827bc29e0df8b0a245ba70a32f84c4e2ec3c4af1ad4f5d4` |
| `a06-1` | `CP5L3R55ResolveDemandFrame` | `a06-1/CP5L3R55ResolveDemandFrame/receipt.json` | `04b79d684fd5e891492e573aa89b3e214a977797a98d62a8a50c256e9a363d9a` |
| `a07-1` | `CP5L3R55CommittedDemandFrame` | `a07-1/CP5L3R55CommittedDemandFrame/receipt.json` | `ef46b35895551581be2c3bb7d6a765437d13af638aa67690a5a905e9a3c66c7d` |
| `b01-3` | `CP5L3R55StrictRanksDistinct` | `b01-3/CP5L3R55StrictRanksDistinct/receipt.json` | `122155913f56e3f0f61249bc8d705960919a1a358395bcd25ebda5bc352f18b0` |
| `b02-1` | `CP5L3R55OriginalDemandDistinct` | `b02-1/CP5L3R55OriginalDemandDistinct/receipt.json` | `27f14619aab560c63e6d0c380f473a3eeaef93abfb027cb8beb7c8c7b3f8525a` |
| `b03-1` | `CP5L3R55EdgeUnavailable` | `b03-1/CP5L3R55EdgeUnavailable/receipt.json` | `498c8e41fefe645af41c80cf1aae33676d25860d81480d0051f63d6a229544a1` |
| `b04-2` | `CP5L3R55PrefixUnavailable` | `b04-2/CP5L3R55PrefixUnavailable/receipt.json` | `de4b4058006ac49278bf55b1b1a149b481a8a0306e967fbbbe21e13f9e181ea5` |
| `b05-1` | `CP5L3R55LocatedOriginAvailable` | `b05-1/CP5L3R55LocatedOriginAvailable/receipt.json` | `40bf24c51757ff53efc4dff58b590168f314813c56cfbcfa72a0ce93df9554fc` |
| `c01-1` | `CP5L3R55EmptyResolution` | `c01-1/CP5L3R55EmptyResolution/receipt.json` | `e86c779ae39057626b6605512f282c36b960b26509de468f6c974b8655b5a8c3` |
| `c02-1` | `CP5L3R55MatchedDependenciesEmpty` | `c02-1/CP5L3R55MatchedDependenciesEmpty/receipt.json` | `586e1a14edd1dfd4aee9f680d167a10f03d7dab726d52ea09f61ddb094a26ebb` |
| `c03-2` | `CP5L3R55MatchedBoundaryCapability` | `c03-2/CP5L3R55MatchedBoundaryCapability/receipt.json` | `0685e74893b113c1b5e215cead96ac22acb8347a732891ea85ac989f72488899` |
| Package | `dgamma` | `PACKAGE/dgamma/receipt.json` | `20216994c0cd015b48af4e4034a27c67c9af51980899571c453d166f264c2766` |

Uncredited diagnostics: B01-1 missing direct CP3 import (`RegistrationProtocol`); B01-2 missing direct Coeffects import (`lookupBinding`); B04-1 reserved identifier `prefix`; C03-1 exit 0 with `Error`, missing direct R48 defining imports for the exact expanded field. All four raw receipts retained, none credited. No dependency rebuild or refresh. Each PASS built its own target only. The package had zero `Building`, empty output, and exactly the same 207 seed pins as L3R54. No FULL.

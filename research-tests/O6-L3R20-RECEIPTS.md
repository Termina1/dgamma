# L3R20 — receipt index

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/l3r20/`. All intervals UTC (2026-12-15).
Source interval `91fe1711b89be9b23b755c1b2235136422d1cd0f` → `f5575633979ab1fc3ce65fd31b6726e68056050e`.
Proof native interval `2026-12-15T09:14:38.100832+00:00`–`2026-12-15T10:07:39.728829+00:00`. Proof natives serial. Largest passing peak 5,878,415,360 B. The highest nonpass peak was 15,155,298,304 B (C25-1 timeout).
Receipts pin source and TTC (or seed set), stdout/stderr, exit and peak. Monitor logs retain timestamps and declared-heavy waits. Nonpasses earn no credit.

| Raw path | SHA-256 | Scope |
|---|---|---|
| `START.md` | `f6b47e56a45678fbb427641bb93642dc4d13a9e0d1de1dddb5cc54ab5d8f43ce` | Entry time, inherited accepted source/seal, local tracking and source checkpoint |
| `SOURCE-GATE.log` | `d2d8e4e2db7aaad89b2dd8eb0b651b4c3ac3909e62ba1d24651bfab1a26db33f` | Clean source HEAD and frozen production/R205/census |
| `SOURCE-CLOSURE.json` | `6f74f2207b8be85e37aa28d75e69d23ccd8eb3567c9adaa21e59af806cfbb17e` | Textual import-closed audit, 527 modules |
| `PROTECTED-ALIAS-REFERENCES.txt` | `f627569c4f27a501a46b3f50383ba7c0e8f0b182c70fb07ba56b58c9763d175f` | Exact occurrence scan, dormant deletion alias and sort declaration only |
| `PROOF-GIT.log` | `2565cdca16fe72c6332b67e01398a5739d54ed5a28f01e703b5039129d51ddb3` | Ordered exact commit/parent chain and binding footers |
| `PROOF-INDEX.json` | `c5311e275d2ad78051dde8636888ef6b954b2ed0a722a09237a05b89f2776a6b` | 64 native starts: 46 binds and 18 nonpasses |
| `PROOF-PINS-VERIFIED.log` | `97f24efbf2f6e732c7f06e80bdcad6bd83970531a31956b43454908e7f29fb1e` | All 46 original proof pins reverified after D |
| `VALIDATION-PLAN.txt` | `7be0eb9f2b0efcc6090bc3c6de2e9c3efd080ea86d11310da8a27c6dc63a226e` | Exact changed/new plus reverse-transitive dependent closure |
| `VALIDATION-STAGES-PLAN.json` | `bd7fe719b9af0da6516afea774e81540e5e99df72f2252361751dd3511ca2a4b` | Topological light/heavy guard groups |
| `VALIDATION-STAGES.json` | `020e22d5ac6a5223c4f45fa7dff3a8f2ed1427f9249cc21649430610f75eb818` | All native times, output and receipt hashes, sampled and conservative peaks |
| `INCREMENTAL-VERIFIED.log` | `7eb503406072118514ea1826f78a350ad1dc5e8f1e355447d44a676785f91a2f` | D46/46 and distinct quiet seeded package/207 |

| Validation artifact | SHA-256 | Native interval | Count / guard / individual peak / sampled monitor sum / conservative peak-sum bound (B) |
|---|---|---|---|
| `package/dgamma/receipt.json` | `f08aea6a5822cfb9e2fb47ff07d0ca12e45a4158d0a174721d51fbb24146e9a9` | 10:08:35.292449–10:08:52.721253 | 207 seeded modules, zero Building / 18 GiB / 1,029,292,032 / 1,029,292,032 / 1,029,292,032 |
| `d01-18/result.json` | `21635de3954ca17e825d0c3786210f385f9b0c7de87837867900c85fb03b3710` | 10:08:53.148747–10:08:57.175602 | 20/20 / 18 GiB / 300,646,400 / 899,416,064 / 1,142,341,632 |
| `d02-48/result.json` | `abe2edb20ee85d8d7a1b1768f07098cf8baea555fb10360b737289f62897b661` | 10:09:29.046838–10:10:58.425262 | 10/10 / 48 GiB / 5,886,377,984 / 5,886,377,984 / 5,886,377,984 |
| `d03-18/result.json` | `230f502895e776404991dcaa724c547205723fdbc71560145bc23aa92c1f17e5` | 10:10:58.658110–10:10:59.408914 | 1/1 / 18 GiB / 274,874,368 / 274,874,368 / 274,874,368 |
| `d04-48/result.json` | `cc2aaa12a5e613bab37675a0593e4e48cddea40c81c22b0eff478a28de4b1645` | 10:11:10.239719–10:12:18.394965 | 15/15 / 48 GiB / 5,662,097,408 / 5,662,097,408 / 5,662,097,408 |

The conservative overlap bound sums terminal peaks of natives with overlapping native intervals. It is not the sampled monitor sum. Light validation used up to four import-independent jobs; 48 GiB jobs remained serial.

| Selected result | Guarded proof receipt | SHA-256 |
|---|---|---|
| Generic exact CP3 transport using both observation directions | `a06-3/CP5L3R20RenameExactEndpoint/receipt.json` | `a372c9b8ed331e74871160811eed696ccded0939a0f3c3931d7eb17ec514b334` |
| Exact production endpoint predicate at the computed map and R12 tree | `a07-2/CP5L3R20PatchedExactEndpoint/receipt.json` | `1be773cc1ef93771f2161e42740292aa0d77136f6060723f1981678f9ed8ab4e` |
| Two scopes and exact endpoint at the computed map | `a08-2/CP5L3R20PatchedScopedEndpoint/receipt.json` | `1be2cbb1c89172c82ca92d1551e72f7c3b768c99be44423e0cb6e27dfd4b0190` |
| Computed-map CP3 chosen fixture with all old antecedents and genuine A9 | `a10-1/CP5L3R20PatchedCP3Control/receipt.json` | `6fb5e2026293503df8351046055130b2ec21ea6fac1dd788198d90123bfd4eda` |
| Native Begin openings of 0@0 and 1@2 on each original tape | `b03-3/CP5L3R20FixtureNativeOpenings/receipt.json` | `de1b65f3585cda01c473ca1dbe40e13bdb7407aa37c210e7b6afff99c3158d17` |
| Actual paired activations with external/generated parent ancestry | `b06-2/CP5L3R20FixtureActivationPairs/receipt.json` | `f76c16176576190608485755f9a79516737dbdc2f979479c9948052d197f41d1` |
| Readback of both generated ledgers | `b08-1/CP5L3R20FixtureLedgerReadback/receipt.json` | `574917227deba142265c161283a3f7dd34c63fcde7c842b861b1d91a79b949cd` |
| Strict rank order through an exact native prefix extension | `b12-1/CP5L3R20RepeatedOpenings/receipt.json` | `a39422f5b189b1766ae9439794dd37e25276f4c53be7a55a4a2c1628139f8e65` |
| Read actual CP3 Begin occurrence and source cut | `b13-1/CP5L3R20LocatedOpening/receipt.json` | `0bc0fa83dd836f51eab76baa088b6589a1a49cd37e7081b27f80e8dfca8b0f0f` |
| Exact output for each of the three genuine candidate queries | `c07-1/CP5L3R20FixtureSelectExact/receipt.json` | `488d10142a7097e7961082b47f829cb3c7643313e29e547ce01e1c3c464d4a42` |
| Independent birth and activation ancestry eligibility | `c08-1/CP5L3R20FixtureEligibility/receipt.json` | `7d180430a732126405a1ba11593213d84ceb1d59767374ac8dc7d4239a1d1ba4` |
| Observed candidate and its independent certificate | `c09-1/CP5L3R20FixtureCertifiedHit/receipt.json` | `6f7aac6f2eae338780bbec38f44445422693eb22f0d47121d3110779ba26ee04` |
| Exact bidirectional fixture pool stamp coverage | `c11-3/CP5L3R20FixturePoolCoverage/receipt.json` | `e642bb9af147d1948c479e459018f853f5507ffaaa80c521a38d12bad433cdea` |
| Missing/ambiguous alternatives retain distinct outcomes | `c12-1/CP5L3R20FixtureAmbiguity/receipt.json` | `945ba12b5948f2158d6e4e4195d3a08ddbadc6c6111e9186d15b8caaaddf633c` |
| Actual certified batch reads [(1,1),(2,2)] | `c14-2/CP5L3R20CertifiedSiblingBatchExact/receipt.json` | `1a3af9c548cf78557ba5d5bdcc9cc38debdc3fb1d8a0a1d693cc201220924191` |
| Certified batch extension output is the R19 map | `c16-2/CP5L3R20CertifiedExtensionExact/receipt.json` | `64e0c5e44ca60d52d4ba0d84e9216971d680e9d649cca8f0644fa996ea283bb6` |
| Both crossed raw directions and genuine A9 stamped readbacks | `c17-1/CP5L3R20CrossedInputReadbacks/receipt.json` | `80aff24b66b08551b275ee01333bc09cd4e2e4ae986cfd646fa7209e0eb80345` |
| Certified map is the output of the full scoped chosen fixture | `c18-1/CP5L3R20CertifiedChosenResult/receipt.json` | `f6a6a8c5f9a76437e461ef904e407a778800b3f41fb1806f8573fa24cfa345a8` |
| Bilateral selector-backed fixed-map A premise at identity input | `c22-1/CP5L3R20SelectedFixedBirthEvidence/receipt.json` | `cecb6a4c9249a4371c420f4f8260342e4d5619b929d4779c5510afea6bc97316` |
| Fixed-index CP3 control consumes selected matches without A9 | `c23-1/CP5L3R20SelectedFixedControl/receipt.json` | `5a0f519fe88ff75a2e4f3674a463eca20d6fab7f4728c7b05fef9c69344613ec` |
| Authentic crossed 1→2 edge is structurally ineligible | `c24-1/CP5L3R20CrossedSelectionIneligible/receipt.json` | `8d7be628eca4d7968b2c5b1cb9a8c497746b2f250c7156fe81882f46fbda2e00` |

Nonpasses (no credit): `a01-1`, `a02-1`, `a03-1`, `a06-1`, `a06-2`, `a07-1`, `a08-1`, `b03-1`, `b03-2`, `b04-1`, `b04-2`, `b04-3`, `b06-1`, `c11-1`, `c11-2`, `c14-1`, `c16-1`, `c25-1`. No cache-refresh native was needed.

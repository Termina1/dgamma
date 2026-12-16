# L3R45 — receipt index

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/l3r45/`. Source `d8a8673b861f151249f0ce40857649170e44b139` → `e1be8d0f665b4871f786cfa1636b6c02cdf6fa6f`; full-index diff SHA-256 `cda61a009cffe2b344aa6c518a9ea13167edb63ca7ad1feba832e028b31551e7`.

Proof natives 2026-12-15T23:47:24.915657+00:00–2026-12-15T23:58:23.704152+00:00 (22 starts, 19 binds). D 2026-12-15T23:59:01.448438+00:00–2026-12-15T23:59:08.086913+00:00 (19 light; ≤4 pairwise independent). Separate package/207 2026-12-15T23:59:29.049469+00:00–2026-12-15T23:59:47.026698+00:00.

| Raw artifact | SHA-256 | Scope |
|---|---|---|
| `START.txt` | `aeff04c984a5726d5601583b7ca27e3ac61e332f1a34dd1aacc06135b0ca12f9` | Prior verdict and shift times |
| `R44-REVIEW-READBACK.md` | `6cbf333e30d24bc314bad0ff299ee191f9ffd610bcc2960a78f28a9ecd44d9ed` | Regular R44 verdict/no P2 |
| `SOURCE-IDENTITY.json` | `9afb369e6c5b98c11efe35e891a2c61bee197a3dd97eac67a6e5bd947b15d13b` | Exact Git source range and targets |
| `SOURCE.full-index.diff` | `cda61a009cffe2b344aa6c518a9ea13167edb63ca7ad1feba832e028b31551e7` | Complete source-only diff |
| `SOURCE-CLOSURE.json` | `77c024f09f28858afbfe7b259c140bd493aedbaa43d26a0ba21c8e680a7703e7` | All 262 pinned project-source imports and code scan |
| `TERM-PATH.md` | `5f18c72cd5b9636724be29a548ab24b717dfabad1dfb06d13178e6c161dc2b6b` | Source readback; protected-term checks |
| `NEXT-GENERAL-LEAD.md` | `d6bd267db7f0f62b53aa49c03b7b25566e51abc497a28f5fb0fd795befa4388c` | Proposed, unstarted transport after the static iff |
| `PROOF-INDEX.json` | `e91ddc43dd4d60a1b8e0ef70200755da72914fef6fb7d17ac8b6c1b02bd255be` | All 22 proof receipts and 19 fresh bind logs |
| `D-PLAN.txt` | `6875fd64fa80d10606132b9c6e5b6b03e61ec1f065c708b147a27ea9a0bd244c` | Exact incremental target order |
| `D-PRECHECK.json` | `a2f90b120b2b310da2e7714187c45591b44f41118890294d80501c1dfab22901` | Independent ready frontiers and light guard |
| `D-OVERLAPS.json` | `fdb147f1897e993c25ecdb68299c1b2a9ecab88bb036207963449a15bc8278ff` | Observed overlap and transitive independence |
| `VALIDATION-INDEX.json` | `3e57db71f623d59c709cdaf32000f7f059411f778ac9403a495fc16f255af0b8` | All 19 D receipts and separate package/207 |
| `FINAL-SOURCE-GATE.log` | `ce18688e62fb08695865f3b61695708fbd959e41ae1e07a119f461f25ae388d1` | Clean source, unchanged production, freeze and census |
| `FINAL-VERIFY.log` | `b0f2b16d83613a405cea14139d36f9d99e00c7645c309155583378c2ae87e695` | Final verify.py --since PASS |
| `PROOF-PINS-VERIFIED.log` | `646d3b2723de5bd3824a53f3cec14a931e72c19126995be730545f6def950384` | 19 current proof pins rechecked after D |

| Exact check | Credited proof receipt | SHA-256 |
|---|---|---|
| `CP5L3R45ForwardStaticLookup` | `a01-1/CP5L3R45ForwardStaticLookup/receipt.json` | `75f1425d427a3a6f44203aedc9846d17809ed709e21f235861b5e7966ee9afce` |
| `CP5L3R45BackwardStaticLookup` | `a02-1/CP5L3R45BackwardStaticLookup/receipt.json` | `46680f35c5a0f04739a2b7ef0494e08f565d4c2c21ec3fb599456b3250e101ec` |
| `CP5L3R45StaticBirths` | `a03-1/CP5L3R45StaticBirths/receipt.json` | `111cf6ea5ac069166662ce144e566e25292b695d83ea1a9e60aab026b5a175d4` |
| `CP5L3R45BirthsAtStaticCells` | `a04-1/CP5L3R45BirthsAtStaticCells/receipt.json` | `2d77b4f9bfb29846b38da877ce9a70507fdf50a67c6bd2556c0907bf0ef42170` |
| `CP5L3R45ForwardStaticBirths` | `a05-1/CP5L3R45ForwardStaticBirths/receipt.json` | `e6f3d32ff882ee9c687ea4f3fe9cde74d6e675f0f707d0f040ea1b96cd96865a` |
| `CP5L3R45BackwardStaticBirths` | `a06-1/CP5L3R45BackwardStaticBirths/receipt.json` | `f00dbbcfc6fc62746fec8227b155598619a1b7885baee96c89a180a3d45f4ed7` |
| `CP5L3R45StaticParentReads` | `b01-1/CP5L3R45StaticParentReads/receipt.json` | `d5cca92a08b53ffb5cf43bc5937a2657884a928d60ba64fad0203cf0867e8be3` |
| `CP5L3R45StaticRetireTransfers` | `b02-2/CP5L3R45StaticRetireTransfers/receipt.json` | `8498b3774623b90eb61f741a73f50a96080fe945374b054145e7baaa2f67bde7` |
| `CP5L3R45PortableAtStaticBirths` | `b03-1/CP5L3R45PortableAtStaticBirths/receipt.json` | `39263c7b123a311945b64247da08d2f02153dc8e66c3faa7669c7e5984f54940` |
| `CP5L3R45PortableFromAllNameStatic` | `b04-1/CP5L3R45PortableFromAllNameStatic/receipt.json` | `3274417a035807d9bfc31a9514f0f432353ae345a09c86ba4b44443289fe43e6` |
| `CP5L3R45PortableStaticEquivalence` | `b05-1/CP5L3R45PortableStaticEquivalence/receipt.json` | `bf8718e873570bf7f1a737a784b5e598442a49319fcc7705f61e1f58197d0efb` |
| `CP5L3R45ClosedLife` | `c01-1/CP5L3R45ClosedLife/receipt.json` | `675f8fbb59036d4aaa6d9ebc5194f89c6537b378c7d2dfb9e5d8d903b2b2bdde` |
| `CP5L3R45ClosedLifeAtLookup` | `c02-2/CP5L3R45ClosedLifeAtLookup/receipt.json` | `f9185205e0889e8f2a859136e7bb801efcca12889845b142c34dc0f7ba70f32a` |
| `CP5L3R45ClosedPhaseTarget` | `c03-1/CP5L3R45ClosedPhaseTarget/receipt.json` | `ce28f8870fdf5234aef39401d0e0dc1c424b3762f9418f9a5e99af7c1b061380` |
| `CP5L3R45QuietLifeFields` | `c04-1/CP5L3R45QuietLifeFields/receipt.json` | `88c12bb83bbb5298fe231ba71fc8e006c6e7cbb3fa0749f6a5decea57f381574` |
| `CP5L3R45QuietLifeSuffices` | `c05-2/CP5L3R45QuietLifeSuffices/receipt.json` | `fb890db742e4a941663a7176322d4e47ccdf94de9776b1a15a374a28a0f87407` |
| `CP5L3R45QuietLifeNecessary` | `c06-1/CP5L3R45QuietLifeNecessary/receipt.json` | `38fba8016e5fbe01b109df5adeca9421e08575726bfdb75adcc5707bb23d0222` |
| `CP5L3R45OrdinaryQuietGap` | `c07-1/CP5L3R45OrdinaryQuietGap/receipt.json` | `568c3dd7f4144999d1fe186a04dc8f1a5ed2d1bd67818a1acdb9ac93d20284ae` |
| `CP5L3R45OrdinaryQuietEquivalence` | `c08-1/CP5L3R45OrdinaryQuietEquivalence/receipt.json` | `99ce92abe43285705c6878644fe5e1e79d75f2aeef04b2cb89e4f82d9f99e130` |
| `dgamma` | `PACKAGE/dgamma/receipt.json` | `bcbb6d549a6d00adf893ad49be5eb46fbac36d7eafe739f7d88158656147575a` |

Largest proof peak 351,830,016 B. Largest D peak 354,287,616 B; max measured D live peak sum 957,349,888 B. Seeded package exit 0, zero `Building`, both streams empty, 1,029,242,880 B peak. No cache refresh. All receipts pin exact source, TTC or package seeds, logs, peak RSS and exit. Full stdout/stderr and RSS remain raw.

Uncredited B02-1 (missing direct defining import of `L3R40RetireAtStamp`), C02-1 (private Boolean contradiction helper), C05-1 (missing explicit `error` index on `RenamedActive`). A premature bind verification on failed C05-1 was rejected before staging; it is not a bind. All succeeded within two attempts. No exhausted retry, parked statement, or invalidated unchanged dependency.

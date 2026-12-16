# L3R46 — receipt index

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/l3r46/`. Source `41fd6b2c6dbbc4c2af381870af98ae070bd7d41d` → `aad3ca61fd57488e9056c084dd7ebd96dd8cd038`; full-index diff SHA-256 `e1932bcb94a28150072d86ea133853a56df2a1934287cb7d283d49f19a62aec5`.

Proof natives 2026-12-16T00:07:20.842734+00:00–2026-12-16T00:19:24.009363+00:00 (27 starts, 21 binds). D 2026-12-16T00:19:58.318637+00:00–2026-12-16T00:20:06.771039+00:00 (21 light; ≤4 pairwise import-independent). Separate package/207 2026-12-16T00:20:07.092643+00:00–2026-12-16T00:20:24.096151+00:00.

| Raw artifact | SHA-256 | Scope |
|---|---|---|
| `ENTRY.md` | `327297edeb827bc6c316e6cef466a302b0e30ddebb8b46ce9e98ec121a48fa8f` | Prior verdict, entry and shift times |
| `SOURCE-IDENTITY.json` | `b8c5d059632fb1ddf51f458c79643041bba8b1db41a9414b666e336c198030b5` | Exact Git source range and targets |
| `SOURCE.full-index.diff` | `e1932bcb94a28150072d86ea133853a56df2a1934287cb7d283d49f19a62aec5` | Complete source-only diff |
| `SOURCE-CLOSURE.json` | `b63f73efd0828554ac89de3311b023ce801c993c4e2d3c666ce9882c0aeea8cc` | 267 project-source imports, Git blob and code scan |
| `TERM-PATH.md` | `954187de6f71c6f81d5572200e21e6d59f6687e399df66ff84b66d94072dd17d` | Source readback; protected-term checks |
| `C-SEEDED-READBACK.json` | `8730eae6c77187406bed55fc31041a7f785dcba174d122ff998c3fbb1615427f` | C support/acyclic availability and TTC pins before import |
| `PROOF-INDEX.json` | `b81a8b012a166ca54c583683f41836df22f1efd95234ce99df3f224e1d4e3a03` | All 27 proof receipts and 21 fresh bind logs |
| `D-PLAN.txt` | `24a6ace50a81364aba348ff18b6a9e36d6aaf97e5979f9687ec475ca0c577627` | Exact incremental target order |
| `D-PRECHECK.json` | `14e153f31991d77b2355925af3c571c8187ae555b99e9853c7e88ba4a125e326` | Independent ready frontiers and light guard classification |
| `D-OVERLAPS.json` | `53da1127510b837f80a1aaa756c32a329b4a019b6988856cb947e9570b29f263` | Observed overlap and transitive independence |
| `VALIDATION-INDEX.json` | `3761949ab5d5146bfa98f7b176313d79146ebe07e8fe2af0877e1878d557d6c6` | All 21 D receipts and separate package/207 |
| `FINAL-SOURCE-GATE.log` | `2afb2be6d4f4562073ab7b0ef32de3e1c9bd70c152c77f06acffa76b3832177b` | Clean source, unchanged production, freeze and census |
| `FINAL-VERIFY.log` | `4a3661fbf52e2f414267ee551d4be95c611b2beb99cf67d162d0361bd66e7205` | Final verify.py --since PASS |
| `PROOF-PINS-VERIFIED.log` | `c13d8fab241b76e193b54248c9527e3f8c6a7210d8c7f37433d33a8cf8d3b9ef` | 21 current proof pins rechecked after D |

| Exact check | Credited proof receipt | SHA-256 |
|---|---|---|
| `CP5L3R46ProviderWitness` | `a01-2/CP5L3R46ProviderWitness/receipt.json` | `06aa876eafbd888a088f7a96534a663e89029c5df286430d060fce0ab7d967f6` |
| `CP5L3R46ProviderHit` | `a02-1/CP5L3R46ProviderHit/receipt.json` | `5310e4dc06757df5497ea5800bc04f4d3aa6443da3c72e31ed5e7f8fc6c200f3` |
| `CP5L3R46RetiredClause` | `a03-1/CP5L3R46RetiredClause/receipt.json` | `44ddb8e04bbe9a893c8eb79d7352ebe53b9f0fcc93b52ea173ad2f2cedb61a47` |
| `CP5L3R46SupportedEntryUnretired` | `a04-1/CP5L3R46SupportedEntryUnretired/receipt.json` | `960c2449a93ed4162538a0e1138a4b86dbfd0f0b9ca0ad9aee2b1b29bf6e7bf3` |
| `CP5L3R46SupportedStaticPair` | `a05-2/CP5L3R46SupportedStaticPair/receipt.json` | `6fde5ff34a6268a0514c84e8a587944d64672c46ac8c40954634187f1b801889` |
| `CP5L3R46LookupAtMember` | `a06-1/CP5L3R46LookupAtMember/receipt.json` | `aa712e5b70cdf865d1c53564b69892b220b3be56882e983320a2a6cc5268217e` |
| `CP5L3R46MemberAtLookup` | `a07-1/CP5L3R46MemberAtLookup/receipt.json` | `e4d7e0f9c7bef9c871444f0c25eec2953878f3d6288fcaa7128eccb98ecf31fd` |
| `CP5L3R46ProviderForward` | `a08-2/CP5L3R46ProviderForward/receipt.json` | `4a66208c08a81812b2be073a2a36512ff58aa6cc3bb69082c02d8b92dd4cc737` |
| `CP5L3R46ProviderBackward` | `a09-1/CP5L3R46ProviderBackward/receipt.json` | `ecf63b2d15d4369ee97236a3453e34691900fd3cb5b574f846d4214b97de1369` |
| `CP5L3R46ProviderAgreement` | `a10-1/CP5L3R46ProviderAgreement/receipt.json` | `3d8ca5a35be2c9ddd412084191bdf5e1e166acb24c0f8175b08e60473854b053` |
| `CP5L3R46DependencyAgreement` | `a11-1/CP5L3R46DependencyAgreement/receipt.json` | `8b7273a7ab280bb565ef2afa4496e33bb2ed00bd79713caebd56afd6fb235452` |
| `CP5L3R46ParentAgreement` | `b01-2/CP5L3R46ParentAgreement/receipt.json` | `d8f6583e8b661997bfeb48142162af89fa3a6420418c7d26f51aae91b8676135` |
| `CP5L3R46OrdinaryClause` | `b02-3/CP5L3R46OrdinaryClause/receipt.json` | `90ed40a4c4b13c215353866ca200509e435aad4dc04b61696c710aa1d69e6633` |
| `CP5L3R46VestigialClause` | `b03-1/CP5L3R46VestigialClause/receipt.json` | `c6b0dc183e4fa038450407e87d2d0ce6c970b7251539211d04fdf198a68c74c5` |
| `CP5L3R46ClauseAgreement` | `b04-1/CP5L3R46ClauseAgreement/receipt.json` | `ceea75fef6381c9ac07a5679a1fd136c01092f79f0903f7cef4d557453689922` |
| `CP5L3R46TransportSolution` | `b05-1/CP5L3R46TransportSolution/receipt.json` | `0c3b75a97acfdd3ed4d488d4d1e0851caef4c60d7bb343a4bf2bbf3fce38eed1` |
| `CP5L3R46ReachedSupportActive` | `c01-1/CP5L3R46ReachedSupportActive/receipt.json` | `2b4f59d2c2f256e6c623fa70f3499af6535f13b0080be91838a1a69650f09cd5` |
| `CP5L3R46OriginalSupportAgreement` | `c02-1/CP5L3R46OriginalSupportAgreement/receipt.json` | `33c425f6e5740d61ba4ac1b010bc46ca91f95bc08756744aba2d8307f704caa0` |
| `CP5L3R46OriginalActiveAgreement` | `c03-1/CP5L3R46OriginalActiveAgreement/receipt.json` | `93e1e4d30e68c323e4c125abbff2fe14cd5f7927057a88bca9b56b847b6b0536` |
| `CP5L3R46ActiveAtTarget` | `c04-1/CP5L3R46ActiveAtTarget/receipt.json` | `f2cff754628428b5b19b17933bba2679bd830085c78f0cde72cdbbbb38edabf5` |
| `CP5L3R46OriginalTargetPresence` | `c05-1/CP5L3R46OriginalTargetPresence/receipt.json` | `d61e043d31b7dc0f6ef93218f7eed01689dead4b957d5c39b9d95cd5e5600432` |
| `dgamma` | `PACKAGE/dgamma/receipt.json` | `5657457c3082ba985178d8486aaecd6387be848bafd504e252fe7a5281175226` |

Largest proof peak 354,435,072 B. Largest D peak 354,582,528 B; max recorded D live peak sum 602,800,128 B. Seeded package exit 0, zero `Building`, both streams empty, 1,029,259,264 B peak. No cache refresh. All receipts pin exact source, TTC or package seeds, logs, peak RSS and exit. Full stdout/stderr and RSS remain raw.

Uncredited A01-1 and A08-1 (explicit `FiberAt`/registry higher-order indices), A05-1 (explicit `lookupFiber` indices under `Nothing`), B01-1 (explicit Bool equality kind in the case result), B02-1 (lazy right argument of `(&&)`), B02-2 (syntactically identical stuck case terms; solved by actual fiber-parent constructor patterns). B02 completed on attempt 3; no exhausted or parked seam, unchanged dependency rebuild, or repeat of a valid D.

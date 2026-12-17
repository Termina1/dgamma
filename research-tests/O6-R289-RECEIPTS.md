# R289 receipt index

Raw root `/Volumes/Anvil/Work/dgamma-raw/r289/`. Source `adf17fc2aa1e632699faacd367945519a5c127b4` / tree `6d75c96afa2c812f5227519cecbeaf518ffdbb03`, base `bd050b594fffe7efe85da1851edf5a492850a651`.

## Guarded proof binds (11, 10 current pins)

Every qualified research native: exit 0, one own Building, no Error, fresh TTC. Proof and D agree on 10/10 current source/TTC pins. B01 is a real qualified bind at its original source/TTC and is superseded by B02; its receipt is retained but not reverified against current bytes.
Qualified proof window `2026-12-16T08:07:43.720863+00:00` → `2026-12-16T08:37:05.785645+00:00`; max own native-tree RSS 4,559,486,976 B.

| Bind | Proof receipt and SHA-256 |
|---|---|
| `6c5fbc37bd` | `A01-1/R289PhysicalReadback/receipt.json` `b546d8c77483805f544b21427d5167a7aa75b4aae3c6440bce3875dcf897ac64` |
| `7ee158adc5` | `A02-1/R289CertifiedTryPhysical/receipt.json` `cea6abb17094ddee9ac76d22c61469829875ffc8be9ffdf635d300dd5561bae9` |
| `098ee99c07` | `A03-1/R289PhysicalProjection/receipt.json` `3efe34afe41eac138ea6769528f27e238e4e81409c4b2b34cc3c8cf1870cdbb6` |
| `05dd354d03` | `A04-1/R289TerminalRefusal/receipt.json` `cb2c3d33775116d78a3aaa908dd458f663dfc9f5c3ea986d866de1c3d2278546` |
| `0d13153ac0` | `A05-1/R289ReadCertifiedTerminal/receipt.json` `e964bbc4c4b8c7c1d32aba1180cb90efce1ab3b2ba105c14a09c3e82e0e7eca6` |
| `ab455999b3` (superseded) | `B01-1/R285TryPhysical/receipt.json` `5371f98e2692988eb5d522db31ae57514d8979bc6b552a065adef45fe414310c` |
| `d7e7fc9e8c` | `B02-1/R285TryPhysical/receipt.json` `982c2cbcd1da3787d0148690022332ef30e56caa5a14064f47cde5117911bd36` |
| `8cb4ff082b` | `C01-1/R289FirstOrchestration/receipt.json` `171212fcc49451a821f08a92f2f5624af1a2ddb40fd95daa7a0b37b64ff03893` |
| `5c3019f957` | `C02-3/R289ClassifyCertifiedTerminal/receipt.json` `ae989a79c624b329b2ebda11f40cff2e2bc89df5f25ec21530cc04bb0ed890cd` |
| `e0b6dd8b57` | `C03-1/R289FullWidthOrFirstOrchestration/receipt.json` `638d60966fa747a3fcd59a386e82e5f3f8e5d214a55b4ba53371ae5db0b74149` |
| `adf17fc2aa` | `C04-1/R289FullWidthFromRoster/receipt.json` `9ca41d118674ac56c5dc61a70d887c9629ba7de7b0d02ba49d013362b9e10caf` |

## Incremental validation (33/33; 29 before C, 4 final)

Actual pre-C topo plan `B-ACTUAL-CLOSURE.txt`, verified 29 current receipt paths in `B-D-QUALIFIED-PATHS.txt`; final plan `FINAL-PLAN.txt`, actual closure checked by the verifier. D guards 48 GiB, serial; the complete matrix below is in dependency order. `D-BARRIER` supplied 12 valid prefix receipts **individually**; its rejected receipt is not passed to verification. The tail authorized after the timer supplies 17, then C supplies four. No qualified D repeated, no dependency rebuild or cache-refresh V. No CP4SupportSolution re-elaboration or FULL.
Qualified D window `2026-12-16T08:13:01.958381+00:00` → `2026-12-16T08:39:52.055427+00:00`; max accounted own D RSS 11,770,871,808 B, max accounted D live-peak sum 11,770,871,808 B.

| D receipt | SHA-256 |
|---|---|
| `D-C/R289FirstOrchestration/receipt.json` | `efb8d92f2e3ecb1ed6e71854017773ff6047b058a8ec0534d5b7f8331894ab8f` |
| `D-BARRIER/R289PhysicalReadback/receipt.json` | `c97a4c545f0871927693837d96af2e171429ceb1e02e614a19a9b2cc7d4f77f8` |
| `D-BARRIER/R289TerminalRefusal/receipt.json` | `8dc8e3f1d38be6bf3d9ce581542ee8b62a5905e11456a6bcd668e1a8ff9ba517` |
| `D-C/R289ClassifyCertifiedTerminal/receipt.json` | `dc0465f86e7a88c19769b3cc85d81c5e54f64c7fabee2cd3a18437a0a2f78452` |
| `D-BARRIER/R289CertifiedTryPhysical/receipt.json` | `ba319ff47105715200e875b925e1883e691720621c8910d40bd6521d8788f251` |
| `D-BARRIER/R289PhysicalProjection/receipt.json` | `aed612942b70840b311d776133f4fb88bae2c84d7e74846513ce966a7aad987a` |
| `D-BARRIER/R289ReadCertifiedTerminal/receipt.json` | `bf173fd43f3f3d3f9c3ad230405e45fc2132307870b61b86ceceb04c7c70e056` |
| `D-BARRIER/R285TryPhysical/receipt.json` | `eea8dd304a473085bb2c2a3b97baf53632b29ea80833d0c565d0c418483c36ff` |
| `D-BARRIER/R286LocalVeto/receipt.json` | `d4c095714031bece653637760a5dcdfbf6dc842d7fd7726bff1de0beb2cde204` |
| `D-BARRIER/R285Sweep/receipt.json` | `2ee265a9e329ee2efa9e42a57f1b6041816f1087423791ac0feb2638151f744f` |
| `D-BARRIER/R285SweepLast/receipt.json` | `8a38392081c4f37a234ffef30207356dc2380675d17793ad5964166d4c286de7` |
| `D-BARRIER/R285SweepSites/receipt.json` | `33e7458044dca9227cd466148eff3d29977d7988749dc87033f3b6dcb90943b4` |
| `D-BARRIER/R285SweepRightFollows/receipt.json` | `33461b0a13fb650a9b5b7b2f1c8012c3b26ccfbc8c341d7ac278a4e46952eecb` |
| `D-BARRIER/R285SweepLeftDisplacement/receipt.json` | `92b86b253277ba06425ddc5a321a5d7b3136d545f37f87ee5e52de8601767cca` |
| `D-BARRIER-TAIL/R285SweepResidue/receipt.json` | `ce641b2980b64db69c82d0f57d81ba648c6203e7facb3e2b569188195ab9dfb8` |
| `D-BARRIER-TAIL/R285SweepStoredPrefix/receipt.json` | `fe2fecd3a719af806a8a6a5e8b5f15fd2677df7d33063efea6c21eb4658cf3e7` |
| `D-BARRIER-TAIL/R287SweepControlLookup/receipt.json` | `5d5d158ffaf6acc5e6e6f52f8af231c2aaaab696545606675225b8b5b217ba77` |
| `D-BARRIER-TAIL/R285ReadPendingOrigin/receipt.json` | `3f1e4773a5d330c8b7e4ef8725429249c5f68a87fafadd04374a966a51d631d1` |
| `D-BARRIER-TAIL/R286SerialSweepPrefix/receipt.json` | `717edf6f705c1c269ee54c22e360da9cd5cdcd1f251974365a657e21cc485c19` |
| `D-BARRIER-TAIL/R287IdentitySweepRow/receipt.json` | `d76dac2637862733d3745154b73bbf8d1dd320b73f627fc53708cfb51231ed9a` |
| `D-BARRIER-TAIL/R285ContinueFromHop/receipt.json` | `e0f16e7e69555cab2531dd6d98662ed4ccae8efba7acb755eb3c4907be14a1e8` |
| `D-BARRIER-TAIL/R285RunSweep/receipt.json` | `b86b341189fe6eddd81d416b3f71768292ae7511de32c83b9f237aa0f1d7f8c4` |
| `D-BARRIER-TAIL/R285SweepAfterHop/receipt.json` | `6831a313b230fada1c1d6416e709b9c6a4c04b3b85643fe1691dbe46bd61f376` |
| `D-BARRIER-TAIL/R286SweepOriginalRole/receipt.json` | `39393d4cea701bfc3b99dddb11c919a8dfe4db87361258f942805cce9e1073a7` |
| `D-BARRIER-TAIL/R286ExactOriginalScope/receipt.json` | `99d0b013fb6d0bbf4604b127871f5329f558dbff25678d606f7474f6c369f20d` |
| `D-BARRIER-TAIL/R288SweepPaperRoster/receipt.json` | `5496537472accfa2f94e7ff9e64409f8eef2605c9fd52a5dd0d994725b28e917` |
| `D-BARRIER-TAIL/R286SweepSelectedContact/receipt.json` | `e8546b1a8dc267eb4c7d4772bd63a7c89071824fd5bb228f4bc63c629556e01f` |
| `D-BARRIER-TAIL/R288IdentityControlInner/receipt.json` | `56f618f6c8152bc502f996da38e21cb36d800883652d68c8457a8d6ae541d908` |
| `D-BARRIER-TAIL/R288IdentityPaperRoster/receipt.json` | `80e2e235f048460f90fccd140c9f6af67b5031f3f9b5c38c703310540cdfaaf6` |
| `D-BARRIER-TAIL/R288AssessTerminalAttempt/receipt.json` | `ccc0574fd0c2b0dd639206a20d71e38351201606b7336cbf89c6078fdf4484b6` |
| `D-BARRIER-TAIL/R288IdentityTerminalReadback/receipt.json` | `c94788f85e26842edb4e632118b98247562def227b5410654c6a5c3924394924` |
| `D-C/R289FullWidthOrFirstOrchestration/receipt.json` | `c08273e9b4b2a4c371e24c0684a1e4c4a46b4cec0f9cf6eb133583eb8d520a72` |
| `D-C/R289FullWidthFromRoster/receipt.json` | `058479c6318ec030e9434d437455c21e1fe3512a9b89426b9dca6941dab831ad` |

## Rejected starts (3; no credit)

| Receipt | Failure | SHA-256 |
|---|---|---|
| `C02-1/R289ClassifyCertifiedTerminal/receipt.json` | 160 s wall, direct dependent case; no usable compiler diagnostic | `69016a9cd5354008345f6b26a2c2d85dfa07841ece7bb4819e5bc4301b0c5abc` |
| `C02-2/R289ClassifyCertifiedTerminal/receipt.json` | 250 s wall, local dependent case; no usable compiler diagnostic | `857c8ab9836e310b760344c33604340032bf5b1d2ba48a9f7b854ba4a3478259` |
| `D-BARRIER/R285SweepResidue/receipt.json` | 210 s wall, authorized suffix retry qualified in 216.431 s; no usable compiler diagnostic | `4b9a64ac250cf04d8c39a7d240f3cdec01918c4e949a31c4d00ddb01a0015c67` |

## Separate package and verification

- `FINAL-PKG/dgamma/receipt.json` `c085fbf8cb1ccf1940742e5811e24a5bcbd030ec53865a8cc9a026b426f3fc7d` — exit 0, 207 seeded entries, zero Building; 1,031,012,352 B peak; 17.224953 s.
- `r289-verify.log` `c85693a681e9bf98b587ee97df8f1d13baef20454f885a2d6fae3013ed691b67` — verifier `--since bd050b59` certifies 33 + package/207.
- `B-D-VERIFY.log` `e145d26f31ea7294bf191c9f2b1e68ae34c282dac2b3a8d930af9ac5fa0f4cc4` — all 29 pre-C receipts verified before proof consumers.
- `PROOF-REVERIFY.log` `9aabea0b6f42709d15c4f14643636cf403a45e1046ab7c0ec178b318ef2add70` — 10 non-superseded qualified proof receipts still match live pins.
- `SOURCE-GATE.log` `cb896dc27a5dba5d124f426c2b7f0275d6621ed2ca95f0ca5bf22c68cf50b1f7` — clean source range, production/freeze/census checks.
- `REVIEW.diff` `6fc6c135ca2baf25b6d6f8c110ef9cfe65385da39f011e2eb24a4c8638add1d0` — source-only immutable review range.
- `DECLARATION-AUDIT.md` `f6d40395f6e6ed02485febc24147fe1bd6a13fa2b04a7e4cf286595e37c2d3e7` — actual declaration/auto path audit.
- `DELETION-IMPORT-PATHS.txt` `c051f031e86fb88d57ff82e5eb03867b44ea9170605251d9682c89a4cd9a56c7` — inherited textual import paths.
- `DELETION-LEXICAL.txt` `a403771bbe7d891892f4ffdfad1216a4ab10a12a0e73d7526bac39b669247ab3` — negative lexical scan (not a TTC dependency inspection).
- `B-PROPOSAL.json` `c0dff0c2a4f775870bdd313c8a553089961089a57be00ad7aba581d3be3b1913` — B candidate SHA pins and all A proofs.
- `B-AUTHORITY.md` `5fcc1606533be883e9d1e968ee7f779ac52c5825e80aa4ecb938192937aee81a` — scope and timer decisions.
- `B-SIGNATURE.txt` `b363605e345ea298974c8c8a935173f1e1eb4a2ce01d721b3343b1ecd16ef839` — exact signature/visibility preservation.
- `B-D-GROUPS.md` `329a311e6f13f46cba44e08087fbad52dfc91d92cf7c96ed0e39590616b0df9c` — guarded pre-C scheduler prechecks.
- `FINAL-GROUPS.md` `1a9e42f8e49687ba87a27d8f45e329942a75ab1014707637ac66a846cf8d31cd` — final C-only scheduler precheck.

48 native starts: 11 bound proof, 2 rejected proof, 33 qualified incremental D, 1 rejected incremental D timer and 1 separate seeded package. No new proof in docs seal.

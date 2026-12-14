# L3R9 — receipt index

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/l3r9/`. All intervals are UTC on 2026-12-14. Proof receipts pin source, TTC when present, stdout/stderr, exit and peak RSS; only positive source binds and fresh D earn credit.

| Raw path | SHA-256 | Scope |
|---|---|---|
| `START.md` | `d3779067fe536cac7cb593daa1179552240631e03dcf32066680a9c661b519bc` | Basis record, 19:36:24.720591Z |
| `L3R8-REVIEW-P2.md` | `634619e6117a516eccd30c52dd718d31de73600c2ad5e2df0d7f0016cf24c9e8` | Additive review clarification before A09 |
| `l3r9-proof-index.json` | `9521a178a1cff9c7bd6fcd6b531c8ab7c4955c141dc93290ef3cfdbbb6dd6f89` | 51 native starts, 33 PASS bind footers and 18 nonpasses. All candidate/stream digests and passed Git binds checked. Proof interval 19:37:58.725277–21:23:35.068065; max accepted peak 5,797,543,936 B. |
| `C03-STOP.md` | `dac071cd8df1d0e1fc06c5271b31e520d06c7e7c1b1da7c5201a21f5093c2eed` | Exhausted; last native exit −9 after monitor interruption, not credited |
| `C12-PARKED.md` | `3c45460ecfcef89d7c582ade9f53b8dae18c1c92f136db1a6ba82584127a7381` | Parked 2/3, no generation-filter certificate |
| `C13-STOP.md` | `514b1b480e9b2aa4c6d71f0232a2c2126aafb8e3891e5b8abe17f6356557cd2f` | Exhausted; no mathematical deletion-choice refutation |
| `C14-PARKED.md` | `552bf42b993062b337ff249d5f522cb1bd0f6d03d6d2120426c03f6ea7456b97` | Parked 2/3; no original-to-projected endpoint package |
| `l3r9-validation-plan.txt` | `13120e5cd5d093a8080f9cf1e1344b7fb5838b7f74f6bf1c06c7550c2d5e6358` | Changed + all transitive dependents since `562764bf` |
| `l3r9-validation-stages.json` | `ae80fee3ecdb91c58e2c23b95088e8dfd97c7e81cb14d2e9edc39d0908f94031` | Topological validation split, retaining declared guard class |
| `l3r9-source-gate.log` | `69446eba27999f26b6885d14d68a88ef11eb0c054eb79612797f0ea65c757607` | Clean source, production, R205, census; the recorded live compiler was outside lane 3 |
| `l3r9-incremental-verified.log` | `46418d5d82a6d14acee01ffc6d0c8f68f13bf4877acabc27dbeeb0ef9142bf5a` | Final verifier with all 33 D receipt hashes and the separate package |

| Validation | Receipt or result SHA-256 | Native interval | Max target peak / max sampled live-peak sum |
|---|---|---|---|
| `l3r9-package/dgamma/receipt.json` | `24eba224ee18ef669b937d72935aa449a761a72bf7459b1c6883330c8dd258bc` | 21:24:18.203216–21:24:35.890178 | 1,029,275,648 B / same; 207 seeds, zero Building |
| `l3r9-d-light0/result.json` | `c9832670991cc4d4c57bb7afaa644b86e9d5992a536c4dd2e4f0ce2980daa906` | 21:24:43.646161–21:24:50.666285 | 1,251,901,440 B / 1,369,538,560 B; 22/22, guard 18 |
| `l3r9-d-heavy1/result.json` | `2c37bdd23b5e8e2acb62136728d5bb8f2e21632e6f295a721c2d0cdd006145b4` | 21:28:23.337478–21:28:45.798141 | 5,797,609,472 B / same; 10/10, serial guard 48 |
| `l3r9-d-light2/result.json` | `cf0a8e9b4c1186064f0471e19df697cc81d5372e7ce2dcd1522b037fa2a6d0d7` | 21:28:56.068693–21:28:56.563501 | 294,469,632 B / same; 1/1, guard 18 |

Every fresh validation has one own Building, exit 0 and no diagnostic. The package is distinct. The 18 proof nonpasses were 11 exit-1 diagnostics, two exit-0 diagnostics, four bounded stops and one house monitor stop. None was credited; all raw attempts are retained.

```text
INCREMENTAL OK 33 + package/207 562764bf5bc74417aa5cba718adc9486eeb03ad1 4310ed1bc5667a4c85de8c78b2f6c3a0615f535b
```

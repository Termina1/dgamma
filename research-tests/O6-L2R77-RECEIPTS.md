# L2R77 — receipt index

Work-relative paths. `proof-index.json` maps all real proof starts to their exact native receipts, candidate bytes by SHA, raw output/RSS hashes and guarded commits (successes only). `source-blob-index.tsv` maps the 66 Git blobs to proof and validation pins. `validation-index.json` pins the exact closure; the seeded package receipt pins all 207 package sources/TTCs.

| Batch | Natives | Jobs cap | Guard GiB | Own Building | Peak RSS (B) | Max sampled live peaks (B) | Last end UTC |
|---|---:|---:|---:|---:|---:|---:|---|
| `d-package` | 1 | 1 | 18 | 0 | 252,329,984 | 252,329,984 | `2026-12-15T16:03:43.964219+00:00` |
| `d-01-heavy` | 66 | 1 | 48 | 66 | 3,452,207,104 | 3,452,207,104 | `2026-12-15T16:06:13.533691+00:00` |

Proof natives serial, guard 48 GiB and per-native 150 s cap. Units A/B/C used 20/26/22 started micros, 30/32/26 starts and 19/25/22 binds. Peak proof RSS 3,045,933,056 B; first start `2026-12-15T15:13:44.438535+00:00`, last end `2026-12-15T16:03:10.713310+00:00`. Credited proofs/validation: sole own Building (quiet package separate), exit 0, no Error, fresh TTC for each target. Six exit-0 Error rejects: `a05-2`, `a07-1`, `a07-2`, `a17-1`, `a17-2`, `c14-1`; 16 other rejects exited 1. No duplicated validation, V, FULL or production/unchanged dependency rebuild. Package + proof + D = 155 actual native starts. Fifteen proof monitor files recorded waiting for an older declared-heavy monitor, not overlapping heavy natives. The post-validation gate timestamp has a main-lane compiler candidate and no lane-2 process.

## Exact evidence pins

- `dgamma-raw/l2r77/START.md` — `a702b3cfd7990bba6312db9eed3fbe177ef73c123c21e045f305f92a78d27ae5`
- `dgamma-raw/l2r77/O6-L2R77-AUDIT.md` — `f0ad8c0906e53f8077a36eca6bcb6914af068b31d4f807b0e11fc9c85ca68efb`
- `dgamma-raw/l2r77/proof-index.json` — `7da97f2bcbf9572962f1c759ef67734041ce5af7a913aa4ad38832265a6026e3`
- `dgamma-raw/l2r77/source-blob-index.tsv` — `06b8db7b5d3d6f63cb4958426dcf16827beb71e456cc044f9be057e395867094`
- `dgamma-raw/l2r77/validation.plan.txt` — `33d742ae8d80c4fc6c55875f107f784bec37cd1a79536e9e273b758748ca1bba`
- `dgamma-raw/l2r77/validation-index.json` — `0851c3990d06edb462645f137ed6b6265c47aff9ed7034c5f354f9327f7f52fe`
- `dgamma-raw/l2r77/evidence-summary.json` — `d68d7c8f95a221e23b5fc657552d0246fa878a1853000f0bc1aead8cd3f07371`
- `dgamma-raw/l2r77/final-source-gate.log` — `960dc3687afda72f85d8f35aa35fc490acdecf8bcd4763806816f64b4ad1c6a7`
- `dgamma-raw/l2r77/post-validation-gate.log` — `fe9afe0ac81a6d3f78ace6c6e25eebcc42b43fecba573fbe1cde89e1f357140b`
- `dgamma-raw/l2r77/incremental.verify.log` — `755f89d6489768021acc9268c40473f764964bf5a29321acc1396d561fb5bbae`
- `dgamma-raw/l2r77/proof-pins.verify.log` — `c4b7cd32175ac2fad95786201d5dc588fe03392eeac9793ba0d2d306d60626a9`
- `dgamma-raw/l2r77/d-package/dgamma/receipt.json` — `64fd6ebf0f1ddf49a59d0c38ba1252dcc483959756a2dd43729bf3ae48d74b4c`
- `dgamma-raw/l2r77/d-01-heavy/result.json` — `c651f91361eac7b326014a39068a4d1f6555d62fe5f62f79f16458a564e9269f`
- `dgamma-raw/l2r77/d-package.monitor.log` — `3a578d443dbd7feedbd368ffd28fef1fc796c95ce6939eb0500c8449c92ea65a`
- `dgamma-raw/l2r77/d-01-heavy.monitor.log` — `93e6c7223b52a5f0d7514cd25ca566d4ab989e2a19ce4e1898192685064e1c58`

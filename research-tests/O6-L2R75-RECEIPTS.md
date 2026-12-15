# L2R75 — receipt index

Work-relative paths. `proof-index.json` maps all real proof starts to their exact native receipts, candidate bytes by SHA, raw output and RSS hashes, and guarded commits (successes only). `source-blob-index.tsv` maps the 47 current Git blobs to proof and validation pins. `validation-index.json` includes the precise closure; the package receipt pins all 207 package sources/TTCs.

| Batch | Natives | Jobs cap | Guard GiB | Own Building | Peak RSS (B) | Max sampled live peaks (B) | Last end UTC |
|---|---:|---:|---:|---:|---:|---:|---|
| `d-package` | 1 | 1 | 18 | 0 | 252,329,984 | 252,329,984 | `2026-12-15T14:29:25.653798+00:00` |
| `d-01-heavy` | 47 | 1 | 48 | 47 | 2,023,620,608 | 2,023,620,608 | `2026-12-15T14:30:38.223943+00:00` |

Proof natives serial, guard 48 GiB and per-native 150 s cap. Units A/B/C used 10/11/26 micros, 11/13/31 starts and 10/11/26 binds. Peak proof RSS 2,034,466,816 B; first start `2026-12-15T14:08:27.716162+00:00`, last end `2026-12-15T14:28:40.270905+00:00`. Credited proofs and targets: sole own Building, exit 0, no Error, fresh TTC. Four exit-0 Error rejects: `c11-1`, `c12-1`, `c24-1`, `c26-1`; the other four rejects exited 1. No duplicated validation, V, FULL, or production/unchanged dependency rebuild. Package + proof + D = 103 native starts. The monitor recorded waits before C11-3 and C13-1; no overlapping heavy native is inferred. The lane-native processes were reaped before staging this index.

## Exact evidence pins

- `dgamma-raw/l2r75/prior-verdict.txt` — `2d5a1a13862318d24a97f33526bd37ffdeea4aeb7a34e0ecd47de02f035522f1`
- `dgamma-raw/l2r75/O6-L2R75-AUDIT.md` — `71dc7f1a07634f3fdce929ada911d74d03783b3cc461b3c2f1deaeaab3a34eb0`
- `dgamma-raw/l2r75/proof-index.json` — `d6df88c2ecc5366f5fa343d66a0e3c2d21f1c0d2f509d69192c1864d6b4e544b`
- `dgamma-raw/l2r75/source-blob-index.tsv` — `6108c86a28aca86fe785bd258779a861b7459562cd108f5f2b48ae06a3a4a34b`
- `dgamma-raw/l2r75/validation.plan.txt` — `9a47c8d0dcb14d188997f1c02915572ed27e69024050514482fb713f6db9a4ba`
- `dgamma-raw/l2r75/validation-index.json` — `aaa26946a58ee5e079c88ec9918e6466d4efcc8717e248e3e39109be2bd849fc`
- `dgamma-raw/l2r75/evidence-summary.json` — `97da0de9dcd0376299eea92aef3b6a2ba3d495ec841398df43986657505df224`
- `dgamma-raw/l2r75/final-source-gate.log` — `14c9125e1f2847cbf4142b840f2197f500a969f75a0ca19a2508a9606c4c3bcd`
- `dgamma-raw/l2r75/post-validation-gate.log` — `36b554d2cfc7ad846f1d3ff6f17f046e932c2774334b1c528e9bbf1161e5b10d`
- `dgamma-raw/l2r75/incremental.verify.log` — `5b5b552527e05f6f6703cc161043b12d399437424e8cc9f4da12eb9849dfe3ff`
- `dgamma-raw/l2r75/proof-pins.verify.log` — `941be19b7730709ba00304b0f6bd2d213112d9956982e108a164e77d2592a1ec`
- `dgamma-raw/l2r75/d-package/dgamma/receipt.json` — `1351b0d926fe4ae33523e0d08d4f9e7cdf7557d6b49d10f7d8d1de7491813ecc`
- `dgamma-raw/l2r75/d-01-heavy/result.json` — `fb8083af101860eedbdc2c50a9b52180643b3c2728724604c01d29f42a8ee283`
- `dgamma-raw/l2r75/d-package.monitor.log` — `b8b10aa724a9d2d6f673890193e87c2045e67b5093d87d428f776cb7b8a6c35b`
- `dgamma-raw/l2r75/d-01-heavy.monitor.log` — `de12b50598946ac9bce8f32838743856343be9f5bb44c5432b68b435f69f5a92`

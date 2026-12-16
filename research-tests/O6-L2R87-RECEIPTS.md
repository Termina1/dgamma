# L2R87 — receipt index

Work-relative paths. `proof-index.json` maps all 17 starts to candidate, logs, monitor/receipt, RSS trace and disposition; every successful source bind is SHA-linked. `source-blob-index.tsv` couples the 12 new Git blobs to proof and validation pins. `validation-index.json` includes all 12 D receipts and the 207 seeded package source/TTC pairs. Same-lane native intervals are strictly disjoint; no CP4SupportSolution re-elaboration.

| Batch | Natives | Jobs cap | Guard GiB | Own Building | Peak RSS (B) | Live peak sum (B) | First start UTC | Last end UTC |
|---|---:|---:|---:|---:|---:|---:|---|---|
| `proof` | 17 | 1 | 48 | 17 | 4,481,449,984 | 4,481,449,984 | `2026-12-15T21:49:48.361632+00:00` | `2026-12-15T21:59:58.234591+00:00` |
| `d-heavy` | 12 | 1 | 48 | 12 | 4,480,434,176 | 4,480,434,176 | `2026-12-15T22:00:20.365345+00:00` | `2026-12-15T22:02:03.983502+00:00` |
| `d-package` | 1 | 1 | 18 | 0 | 252,329,984 | 252,329,984 | `2026-12-15T22:02:04.306482+00:00` | `2026-12-15T22:02:20.331334+00:00` |

All natives had a 150 s cap. Longest proof and D were `L2R87RemovePhaseScan` (86.377608 s and 85.325882 s). The proof and validation result files are distinct. No external lane's process was sampled, signalled or used as evidence; intervals above support house cross-lane timestamp correlation.

## Exact evidence pins

- `dgamma-raw/l2r87/ENTRY.md` — `6d90ce848d7e0e0686384ffed6f24a53f3dc9173b5b5c57b4db3fe4bb6d84ad9`
- `dgamma-raw/l2r87/PRIOR-REVIEW.md` — `253a9557200d539dde8472f0ab9ed1ce3d6d8834dc61be07f102c5a394eaebc9`
- `dgamma-raw/l2r87/PROOF-DISPOSITIONS.md` — `972953ba5eb3b925af05a8620b2aadcd2edb96d11e6a82fe1eccc9d44730ae34`
- `dgamma-raw/l2r87/O6-L2R87-AUDIT.md` — `453cf418a9fa660ff80c7c451d971692f3f3acea0f0a602807b6e39fe9bede4a`
- `dgamma-raw/l2r87/source-head.raw` — `b2956b53f147f5d658d9db846449794f94ec415ebcbd4e2e5698e278f442021e`
- `dgamma-raw/l2r87/source-ls-files.raw` — `940b981cc43089eba9a9e14fb2add3b83b79763d2b543530e4fd66790ca119fb`
- `dgamma-raw/l2r87/source-commits.raw` — `2d9fc5a59d0f67d38f22bdc6fc7fe7c8c4f513b497a7bbfdad7f2a444154e9a2`
- `dgamma-raw/l2r87/source-numstat.raw` — `c4b1607d85163f326fb391b1822049251688f974b1142d10e25d797e7bcac68f`
- `dgamma-raw/l2r87/source-blob-index.tsv` — `921e1e32c7bcd26ac50a7afd410fad36195a9d32812913c43a5b34ac95f73531`
- `dgamma-raw/l2r87/proof-index.json` — `d5e8cf80c8479ba51f50bbf979a871c6328816e9739a463765d8503565196024`
- `dgamma-raw/l2r87/proof-pins.after-D.log` — `120b741d5d45688c84cd1e2d1800e821e71db3a9ce79866159c7d3ef9c4de1b2`
- `dgamma-raw/l2r87/validation.plan.txt` — `823962d9c10da44774ed43bfc0a313ed4369985371a6758666d07c9640b18049`
- `dgamma-raw/l2r87/validation-changed.raw` — `df992d29dfaa4ba868ef052180707f51efd8b5a1a3c31bcec43d7e550179bc23`
- `dgamma-raw/l2r87/validation-index.json` — `53889ba9904b74d186ec322b680f5f5515126755f8bc978857afdfb7142a6574`
- `dgamma-raw/l2r87/evidence-summary.json` — `b227eed18d4623fc71c5e1ec91def3684408a60c72220139ba7624df80692fa4`
- `dgamma-raw/l2r87/final-source-gate.log` — `007a22509e868401aacf7d12934051e04d799e6ee77411ef93b0a33afb550a6c`
- `dgamma-raw/l2r87/post-validation-gate.log` — `798efa79f1e3d2740f90c8ac7b116fdd135bbad93573ddb028a85f5e8d3bca2f`
- `dgamma-raw/l2r87/incremental.verify.log` — `297deef65e9425fccbbfdff99507bb18a4797fe6c1157bfd102be26802d74f93`
- `dgamma-raw/l2r87/d-heavy/result.json` — `6541991eec44aaa95d2ab2ad7bfd16c17b70ebc1d0603d9bf46a7166098da8ab`
- `dgamma-raw/l2r87/d-heavy.monitor.log` — `853c642af274f7a4af289f54f44ab999db38bbb8cd2905e31d8ffd840b2ca5c1`
- `dgamma-raw/l2r87/d-package/result.json` — `9a8cca47071f91a782a86ec1be8fd0407362e74c4417894e06fda3082fc98f12`
- `dgamma-raw/l2r87/d-package.monitor.log` — `ddc636d09e006628daca2550ec2ac10376af736f3a40822f34ffa0a125ed40b3`
- `dgamma-raw/l2r87/d-package/dgamma/receipt.json` — `541bfbe8a11b3de165c1be49831fe38e08ea0824cd45a6182b78f64b9a6175dc`

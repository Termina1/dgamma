# L2R93 — receipt index

Work-relative paths. `proof-index.json` indexes exact candidates, native receipts/log hashes (source, TTC if present, stdout/stderr), sampled RSS and guarded bind disposition. `source-blob-index.tsv` couples the 36 Git blobs to exact live proof and incremental D receipts; `validation-index.json` includes all 207 package seed pins.

| Batch | Natives | Jobs cap | Guard GiB | Own Building | Peak RSS (B) | Max live peak sum (B) | First start UTC | Last end UTC |
|---|---:|---:|---|---:|---:|---:|---|---|
| `proof` | 56 | 1 | 18 / 48 | 52 | 318,521,344 | 318,521,344 | `2026-12-16T00:11:53.316142+00:00` | `2026-12-16T00:40:36.804991+00:00` |
| `d-light-1` | 4 | 4 | 18 | 4 | 287,965,184 | 287,965,184 | `2026-12-16T00:41:29.808283+00:00` | `2026-12-16T00:41:30.319970+00:00` |
| `d-light-2` | 4 | 4 | 18 | 4 | 252,411,904 | 252,411,904 | `2026-12-16T00:41:30.600042+00:00` | `2026-12-16T00:41:31.057549+00:00` |
| `d-light-3` | 3 | 4 | 18 | 3 | 246,349,824 | 246,349,824 | `2026-12-16T00:41:31.355776+00:00` | `2026-12-16T00:41:31.889614+00:00` |
| `d-light-4` | 1 | 4 | 18 | 1 | 240,861,184 | 240,861,184 | `2026-12-16T00:41:32.184410+00:00` | `2026-12-16T00:41:32.551956+00:00` |
| `d-light-5` | 3 | 4 | 18 | 3 | 270,909,440 | 270,909,440 | `2026-12-16T00:41:32.846944+00:00` | `2026-12-16T00:41:33.433748+00:00` |
| `d-light-6` | 1 | 4 | 18 | 1 | 260,243,456 | 260,243,456 | `2026-12-16T00:41:33.713962+00:00` | `2026-12-16T00:41:34.166347+00:00` |
| `d-light-7` | 1 | 4 | 18 | 1 | 271,810,560 | 271,810,560 | `2026-12-16T00:41:34.459787+00:00` | `2026-12-16T00:41:34.945561+00:00` |
| `d-heavy` | 19 | 1 | 48 | 19 | 324,452,352 | 324,452,352 | `2026-12-16T00:41:36.001675+00:00` | `2026-12-16T00:41:47.331364+00:00` |
| `d-package` | 1 | 1 | 18 | 0 | 252,329,984 | 252,329,984 | `2026-12-16T00:41:47.709272+00:00` | `2026-12-16T00:42:03.865532+00:00` |

Native caps: 60 s light and 150 s heavy for proof/D; separate seeded package 120 s. Proofs serial; light validation groups are pairwise transitively import-independent before launch, heavy group serial. Both package streams were empty. The proof Building column includes own Building lines on rejected runs that printed them; only guarded successes and exact D receipts carry proof/validation credit. External monitor queue waits are timestamp evidence only; no external native sampled or signalled by the writer.

## Exact evidence pins

- `dgamma-raw/l2r93/PRIOR.md` — `5508145a912e85c0369d4650effcb0a0eead55c76044b1b49b62c76f696732a9`
- `dgamma-raw/l2r93/A-QUANTITY-AUTHORITY.md` — `82289c8704b8bafdcf38ec45f032fa84a30715e52919c906e9af692983e68ad6`
- `dgamma-raw/l2r93/C08-COMPANION-AUTHORITY.md` — `f066e813befa47ad5cb3192960a354749d398c912649bae9a0aa506c68ec0f13`
- `dgamma-raw/l2r93/EXHAUSTION.md` — `be3de83333daf068912a8c5e9a99aecae3ce31f9aa103635ff165fb88342ed39`
- `dgamma-raw/l2r93/C08-2-parked.idr` — `4c9f7dcae37190da9f727486eadb2ab4c5c2ea704cf24713b9e1dc98a2c26576`
- `dgamma-raw/l2r93/C13-3-untracked-reverted.idr` — `348e74e173e6f5a682ad230c1696f53b087bf0f2072755fadfefde26b0b2e274`
- `dgamma-raw/l2r93/O6-L2R93-AUDIT.md` — `a72cf79840e9ef81909b14c84c8075f8e7e165d9094d8082ece150897487044b`
- `dgamma-raw/l2r93/source-head.raw` — `da9581d8d4d11ba459b99e37f6a22d2c435548b9f8b3a01b6ff0cccd28ed934a`
- `dgamma-raw/l2r93/source-ls-files.raw` — `0d1208b66eefeb9ea530f27d0e3e3edf1d7cc8498fa3fd36eb75e1f64ae290c1`
- `dgamma-raw/l2r93/source-commits.raw` — `2f11d4ab436f4474f7d8b3825b5b27d28b5b5c89aded2a2a047b0699b09a3198`
- `dgamma-raw/l2r93/source-numstat.raw` — `e66b67b0f1f97334046d13ee5ee17327a97fb1d58dd9ab8298babe542246e2f9`
- `dgamma-raw/l2r93/source-status.raw` — `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`
- `dgamma-raw/l2r93/source-blob-index.tsv` — `5084a1fcb7df99af33c2bf43d549fb7fce1cc00064ed90fa94b1952da71d915b`
- `dgamma-raw/l2r93/proof-index.json` — `0ee1100645d24e67c8cb4a1192c5a5a4b108b12b610dce5aa101cede4bc010c3`
- `dgamma-raw/l2r93/proof-pins.after-D.log` — `cce4a21febbf429b7578bfce1d4ca5607a03dff0eef882e870eed2df861e1bc2`
- `dgamma-raw/l2r93/validation.plan.txt` — `f6b38c3c03d6d9eab882da0c3342f469af433aee8e80f363940e3a24379cb7a2`
- `dgamma-raw/l2r93/validation-groups.json` — `f994402e6dd06989370bc17f1e27dc4e529ff5bff9907baccad1c414ac816ae0`
- `dgamma-raw/l2r93/validation-index.json` — `9ed9c307eec37599da0facd324cb324131e25eef7c8b1e4fabea181296db531c`
- `dgamma-raw/l2r93/final-source-gate.log` — `4a45063ecfaf5f11663626fbc258817dff4f95027fc8c2a7902b01f7c879b5f9`
- `dgamma-raw/l2r93/post-validation-gate.log` — `fed8f27380a7b107e489803d6cdeaaaa67469722bd1601403cff4552f88a2638`
- `dgamma-raw/l2r93/incremental.verify.log` — `088f008d5812311e3705f0dc1a11799ce071dc37a06a0f503395df7d86af755c`
- `dgamma-raw/l2r93/d-light-1/result.json` — `420c44992a27e6995c1c6a62a2d67b159d5264e4b5bb5590309eb69568905810`
- `dgamma-raw/l2r93/d-light-1.monitor.log` — `a796d419e14a2f39dc96d02c6b0e5bd9fb93196cb8dabe55b18aa641540f9949`
- `dgamma-raw/l2r93/d-light-2/result.json` — `eeecd3bd76c4632f00907b40b40a8f8ff9f315a2ba89199baebb51151d118ca2`
- `dgamma-raw/l2r93/d-light-2.monitor.log` — `bc985054fb68194b5bff7db4f9ba788012ae288cc07a445be628426a3fe934ac`
- `dgamma-raw/l2r93/d-light-3/result.json` — `f689699ab4dc53349fe3a886706cc21327abd93c71799f601ce426ab24e7f41d`
- `dgamma-raw/l2r93/d-light-3.monitor.log` — `d549f53404b8e4fd732257ae552be10de79418395ae4c1dda6934d567b7514d7`
- `dgamma-raw/l2r93/d-light-4/result.json` — `e68a5bb119e1b67f604df0e170e050780e4efcc783c3afc58d20432bfbd86e2c`
- `dgamma-raw/l2r93/d-light-4.monitor.log` — `14295aa68fa9e1155dcd1e35472777a8194efd2f6b043aec7695106807c28633`
- `dgamma-raw/l2r93/d-light-5/result.json` — `db271430f3ced70c8e20c9a8b5f56059911b7aff4e8b0c5e3f529272e4bdce97`
- `dgamma-raw/l2r93/d-light-5.monitor.log` — `6e173ed48f622ab900de7071030e1c92a161f46488032e9cb1f1634c1626000f`
- `dgamma-raw/l2r93/d-light-6/result.json` — `074f7b00743ee171acd9e0578f3f6b74091d17b0418a7b4ed8ae0a59adb19e72`
- `dgamma-raw/l2r93/d-light-6.monitor.log` — `b3bb4d4393d5bfc5b094a581b28e2099ff9aa012ff8b2f740f789de0684621a5`
- `dgamma-raw/l2r93/d-light-7/result.json` — `8b2c900ae83e51044755ca929a6c282744be0f7c28ac13ed3940201303de572d`
- `dgamma-raw/l2r93/d-light-7.monitor.log` — `f784c704e5b8b22644ab107000a12b81167cc5db67cb6c95073eaec73f35554f`
- `dgamma-raw/l2r93/d-heavy/result.json` — `26bb7d8d90abeb862f345eeda6931b7c6b1917e23f828304e5ff6a44587b7c1e`
- `dgamma-raw/l2r93/d-heavy.monitor.log` — `fc338fe4101cb89053075ed2f21e7d9a06944298ea43681eac27e33282035ed1`
- `dgamma-raw/l2r93/d-package/result.json` — `94893d475a1b28a9e6015f8def993d3974f1b621e4491e9e08fb58cd6c7ac9de`
- `dgamma-raw/l2r93/d-package.monitor.log` — `67859d290f5a68a73c6e47bc62137788fb8333ebea39193f309151868d235be5`

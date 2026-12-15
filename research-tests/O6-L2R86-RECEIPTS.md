# L2R86 — receipt index

Work-relative paths. `proof-index.json` maps all 46 starts to candidate, logs, monitor/receipt, RSS trace and disposition; every successful source bind is SHA-linked. `source-blob-index.tsv` couples the 29 new Git blobs to proof and validation pins. `validation-index.json` includes all 29 D receipts and the 207 seeded package source/TTC pairs. Same-lane native intervals are strictly disjoint; no CP4SupportSolution re-elaboration.

| Batch | Natives | Jobs cap | Guard GiB | Own Building | Peak RSS (B) | Live peak sum (B) | First start UTC | Last end UTC |
|---|---:|---:|---:|---:|---:|---:|---|---|
| `proof` | 46 | 1 | 48 | 46 | 2,245,001,216 | 2,245,001,216 | `2026-12-15T21:16:23.291358+00:00` | `2026-12-15T21:42:00.204763+00:00` |
| `d-heavy` | 29 | 1 | 48 | 29 | 2,174,222,336 | 2,174,222,336 | `2026-12-15T21:42:25.405945+00:00` | `2026-12-15T21:42:47.578783+00:00` |
| `d-package` | 1 | 1 | 18 | 0 | 252,329,984 | 252,329,984 | `2026-12-15T21:42:49.986881+00:00` | `2026-12-15T21:43:06.036316+00:00` |

Native limits 150 s. A/B/C starts 24/12/10 and binds 12/10/7. No validation reject, traceback from a native, timeout, RSS stop, unexpected dependency rebuild, V or FULL. See `PROOF-DISPOSITIONS.md` for the seventeen diagnostic rejects, and `PRE-REAP-VERIFY.md` for the compiler-free early verifier invocation.

## Exact evidence pins

- `dgamma-raw/l2r86/START.md` — `2a35131e893bd790056808ab299410ac7db58df542e60604f324cf1ab7501e5a`
- `dgamma-raw/l2r86/PRIOR-REVIEW.md` — `08593cd1914c16eb0cdc01fc2a6522c07cc800d7657a8a0f3bce331a7c883f64`
- `dgamma-raw/l2r86/A10-DISPOSITION.md` — `7dacce9d389a5934adbee76590d4d8495d77d70807698b99f6f116fff39c9e67`
- `dgamma-raw/l2r86/A13-DISPOSITION.md` — `188bac433877b58a4d6a6d462d04901f367ee5dc5e7987b5a0a94163b5e66cb8`
- `dgamma-raw/l2r86/A13-PRIME-AUTHORITY.md` — `1c2983fbee982399f634f56ff071e87341435c675499072c8264fcfa5f977eb1`
- `dgamma-raw/l2r86/B10-DISPOSITION.md` — `9c8a0897f2c18b42d0884756b589fb60c4e7ecf3977e01076cd9b3c198f828f7`
- `dgamma-raw/l2r86/PROOF-DISPOSITIONS.md` — `6163a37166a6f6fe9797824988e42190d9a8566a66aa0bd4e21d2a8f5d289b42`
- `dgamma-raw/l2r86/PRE-REAP-VERIFY.md` — `8cf42ba135256e9dfc67db1d7fe4a5d9d301f42c307f4852a2f6ec5f87aa12fe`
- `dgamma-raw/l2r86/O6-L2R86-AUDIT.md` — `a970656125ef81834ea3df110d066ed585476b412ec15a70b97cd1f8d5029846`
- `dgamma-raw/l2r86/source-head.raw` — `1b569d1426c747bd8cb60c084b52318cb54780e2b612401f89de1a25aa2f7123`
- `dgamma-raw/l2r86/source-ls-files.raw` — `868d88359861c3a520f35f9bd857e72f662f5f537395aa52a9c6895157334a9b`
- `dgamma-raw/l2r86/source-commits.raw` — `173ca4a7972154b231cef7e417a36018b3fbc5f3e099993b7cd44afb2ef6ba04`
- `dgamma-raw/l2r86/source-numstat.raw` — `215a5adf9a86b94e0e01754e508ae39db294b5623b52328395eb1ec401983450`
- `dgamma-raw/l2r86/source-blob-index.tsv` — `d3d3a49121b5c0a6ee6b4dc0120bdbcef098447fc6976aa15c63de530e4e6650`
- `dgamma-raw/l2r86/proof-index.json` — `3be551d125eca9382d49b44d839e876088604631c3cac8c9529891625565ca48`
- `dgamma-raw/l2r86/proof-pins.after-D.log` — `021ea8dbe6633b8514a60a2caddc0850d4fa5ae3383064d78577544b3b13749e`
- `dgamma-raw/l2r86/validation.plan.txt` — `67c9e6ac0a54ce449d7e53e32294bec85acb2499ebf09131f4098b5678427ab0`
- `dgamma-raw/l2r86/validation-changed.raw` — `c1c0e8b520df44079c3ddf23fca67ca4c30e8d1e7156c46d45c92163c0648169`
- `dgamma-raw/l2r86/validation-dispatch.json` — `4b23cbbe75143ae636ecdfc93fd6035556e0128868fb80dbcd281375f134deb7`
- `dgamma-raw/l2r86/validation-index.json` — `e3bd2d0f0bc71c0b8226a1167c2dfe0f46963ac72f18b247954eb1889b62565e`
- `dgamma-raw/l2r86/evidence-summary.json` — `6f55646f3f791f7e9f5a0ff0054126b7cbc70d437c7ab6e8b4c2ddebfce1a924`
- `dgamma-raw/l2r86/final-source-gate.log` — `588b57430c2929d251f2a683cb8aae373f32e3fd74a06aed5c97faa49c2a7fe2`
- `dgamma-raw/l2r86/post-validation-gate.log` — `44405229bd680d67759ebce4e2321f22d62a813d2da080cb04b2830e56670542`
- `dgamma-raw/l2r86/incremental.verify.log` — `433dc12807e63089ee5c46d0fdf0429265c7848cedd08e801586a6849705df8c`
- `dgamma-raw/l2r86/d-heavy/result.json` — `cd76190ca42164fbaa60891469760d25cfa18765d7f024f6979d47d34b3f81db`
- `dgamma-raw/l2r86/d-heavy.monitor.log` — `480f88b1b0a3ef6244e5f15867d28a507f05b61ed06698799b540afe90939361`
- `dgamma-raw/l2r86/d-package/result.json` — `967d6dc25db9decfacccd3aff440432e6eebff04f744dab3d27efe9a64f89609`
- `dgamma-raw/l2r86/d-package.monitor.log` — `35353262944d2a42132c4cd9b8b497f239110c3cdaddf3f0f8bfa9ec71a51ffa`
- `dgamma-raw/l2r86/d-package/dgamma/receipt.json` — `42c91ed18990ed3e3b5e02230709ca8477467777894036d9415671fbe9cf3dbb`

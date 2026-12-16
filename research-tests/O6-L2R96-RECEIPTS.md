# L2R96 — receipt index

Work-relative paths. `proof-index.json` indexes exact candidates, source/TTC pins, receipt/log/RSS digests, and guarded binds. `source-blob-index.tsv` couples the eight current blobs to their proof and validation receipts. `validation-index.json` contains the exact validation targets and all 207 package seed pairs.

| Batch | Natives | Jobs cap | Guard GiB | Own Building | Peak RSS (B) | Recorded monitor `livePeakSum` (B) | First start UTC | Last end UTC |
|---|---:|---:|---:|---:|---:|---:|---|---|
| `proof` | 10 | 1 | 18 / 48 | 10 | 2,444,001,280 | 2,444,001,280 | `2026-12-16T01:25:47.166531+00:00` | `2026-12-16T01:29:59.767725+00:00` |
| `d-light` | 4 | 1 | 18 | 4 | 299,384,832 | 299,384,832 | `2026-12-16T01:30:29.318248+00:00` | `2026-12-16T01:30:31.158138+00:00` |
| `d-heavy` | 4 | 1 | 48 | 4 | 2,449,981,440 | 2,449,981,440 | `2026-12-16T01:30:31.531972+00:00` | `2026-12-16T01:30:36.273562+00:00` |
| `d-package` | 1 | 1 | 18 | 0 | 252,329,984 | 252,329,984 | `2026-12-16T01:30:36.604813+00:00` | `2026-12-16T01:30:52.861373+00:00` |

All batches serial. Caps: 60 s light; 150 s declared-heavy; 120 s seeded package. The recorded `livePeakSum` is a stored monitor field, not an independently measured concurrent maximum. No recorded heavy wait, dependency rebuild or cache refresh. Both package streams empty.

## Proof rejects (retained; not refutations)

| Attempt | Disposition |
|---|---|
| `A03-1` / exit 0 | Missing direct `SlotScanSpine` and index imports; A03-2 passed with those direct imports. `dgamma-raw/l2r96/A03-1/L2R96RunAtFurnishedCut/receipt.json` `7b7f36491137367f89409a3f337c3c9482222c4d06a0982605aeea184b0dce29` |
| `C01-1` / exit 1 | An erased `Subset` argument cannot be inspected by runtime tuple pattern; C01-2 passed by projecting its erased evidence. `dgamma-raw/l2r96/C01-1/L2R96FactorizeFromNativeEarly/receipt.json` `9144e56f388178cae7db7ed6e4fac3fd2a627282fe5a4a354dda26eed3a0df06` |

## Exact evidence pins

- `dgamma-raw/l2r96/START.md` — `25ce3dc1cc580a50e56972c566e7503eb5319f1fe0b42f479f618ca776159b42`
- `dgamma-raw/l2r96/PRIOR-REVIEW-READBACK.md` — `b7ff8cdcf1d3fa26e4998c4641597eb2f0dff2e054d11e1709213c7e9d6be407`
- `dgamma-raw/l2r96/NEXT-NATIVE-RESTORATION.md` — `ad922b17d2d0910e3119615c52e09a6a5121f495b5ff5632169cf9190cb95210`
- `dgamma-raw/l2r96/O6-L2R96-AUDIT.md` — `3611c4c25a9ebcf64ae1b8b29a7ce3bf1e4e21c5716607c0d1fbc917fe0662d4`
- `dgamma-raw/l2r96/source-head.raw` — `1f23bfbbfac2df89c4c359135e2fb7ac681f8da569a8675da2b4c97cdf04a91c`
- `dgamma-raw/l2r96/source-status.raw` — `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`
- `dgamma-raw/l2r96/source-ls-files.raw` — `5071d9c32a3499b68690014c1a8e2f160d56cb90f0e63fe8695fcf320fb0847b`
- `dgamma-raw/l2r96/source-commits.raw` — `6c959ac56d3f3125b510388780604f5a5758221201d8cd3cc587c3f7a3835a1c`
- `dgamma-raw/l2r96/source-numstat.raw` — `6dd1677eece0c5a5927b583ad304af78e97d308eb75dc57efd782d45940ddc98`
- `dgamma-raw/l2r96/source-blob-index.tsv` — `26f4eb5ce80554beac54a8a996d20fe5c6e7ade4a74c3048f5865ab543f66e33`
- `dgamma-raw/l2r96/proof-index.json` — `a3e4436927e8ce3d7234ebb9fa7f384a79d18b6a9981ea6e1badd91af8cec177`
- `dgamma-raw/l2r96/proof-pins.after-D.log` — `5bc9d96900161c67504b93afc4f0114021cf34f5d3cc0adb6b15f62e05f8a403`
- `dgamma-raw/l2r96/validation.plan.txt` — `c06c3ad033126e882765bcc5877653d31f9468355896b502bb47920fea100ac2`
- `dgamma-raw/l2r96/validation-groups.json` — `d501cdf5485497caa00990005dd49f17b786ceefc997497eb0742241c7a1668d`
- `dgamma-raw/l2r96/validation-index.json` — `abcd521069886470f6ee0bfe18345b9d0e8603998b7c0cab35eedc0f368476de`
- `dgamma-raw/l2r96/final-source-gate.log` — `3be3dd6d20019be44ae8ca318d1889dc7ccc70e143b161236dccc5806023c4fa`
- `dgamma-raw/l2r96/post-validation-gate.log` — `28b20a7406ca4b15a6210d4831faae26e2c41d1e58911fc0cf7d4b9e4f5e1676`
- `dgamma-raw/l2r96/incremental.verify.log` — `8571b78f98b569b980fe0937e2eaa24e2f772ba609d146243ab28276d267cf74`
- `dgamma-raw/l2r96/d-light/result.json` — `7465058470d28575f1e1fb47e830a32d15bf01fb4ba4d4f2e6f36646418b88ed`
- `dgamma-raw/l2r96/d-heavy/result.json` — `4bb526bd4b3b13950576e529fdff7febe0dca5953d25adbd491bff5093bfb25a`
- `dgamma-raw/l2r96/d-package/result.json` — `65cae9a9f1ef88453d7cd6d75800ae3ee4bfffe39a3c74289bec51765d094b22`
- `dgamma-raw/l2r96/d-light.monitor.log` — `24cc5f7e21bcddc6aa5dd803b934da2003aaf04b80098331bc3a26f6689c8e38`
- `dgamma-raw/l2r96/d-heavy.monitor.log` — `04f3f9178f15d395cd49f22cf6aa0b5345efe21117feb4c77e39e2848447d3ef`
- `dgamma-raw/l2r96/d-package.monitor.log` — `949639a48697db5c95620243a1f43d9438acd5bd316af4b5842e8601d669c72e`

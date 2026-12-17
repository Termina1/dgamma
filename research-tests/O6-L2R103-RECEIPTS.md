# L2R103 — native receipt index

Work-relative paths. `proof-index.json` indexes exact candidate bytes, receipts, output, resource traces and guarded binds. `source-blob-index.tsv` couples the 15 current source blobs to matching proof and validation pins. `validation-index.json` indexes all D/package receipts; the package receipt pins all 207 seed pairs.

| Batch | Starts | Guard GiB | Building lines | Peak RSS (B) | Recorded monitor livePeakSum (B) | First UTC native start | Last UTC terminal receipt |
|---|---:|---|---:|---:|---:|---|---|
| `proof` | 19 | 18 / 48 | 19 | 1,504,919,552 | 1,504,919,552 | `2026-12-16T05:08:14.861190+00:00` | `2026-12-16T05:40:36.522038+00:00` |
| `d-light1` | 4 | 18 | 4 | 277,282,816 | 277,282,816 | `2026-12-16T05:44:38.083185+00:00` | `2026-12-16T05:44:38.594840+00:00` |
| `d-light2` | 4 | 18 | 4 | 1,531,445,248 | 1,531,445,248 | `2026-12-16T05:44:51.121648+00:00` | `2026-12-16T05:44:52.142775+00:00` |
| `d-light3` | 3 | 18 | 3 | 1,445,298,176 | 1,445,298,176 | `2026-12-16T05:44:59.131089+00:00` | `2026-12-16T05:45:00.127156+00:00` |
| `d-light4` | 1 | 18 | 1 | 1,417,576,448 | 1,417,576,448 | `2026-12-16T05:45:09.591023+00:00` | `2026-12-16T05:45:10.602767+00:00` |
| `d-heavy` | 3 | 48 | 3 | 1,491,320,832 | 1,491,320,832 | `2026-12-16T05:45:18.272733+00:00` | `2026-12-16T05:45:21.666360+00:00` |
| `d-package` | 1 | 18 | 0 | 252,313,600 | 252,313,600 | `2026-12-16T05:45:41.930856+00:00` | `2026-12-16T05:45:58.154357+00:00` |

Proof caps 60–90 s light and 150 s heavy; D caps 90 s light and 150 s heavy; package cap 120 s. Heavy monitor queue waits are outside those native elapsed times. Light D groups had `jobs=4/4/3/1`, with pairwise transitive independence checked before launch; the largest sum of final per-target peaks in any such group was 3,520,806,912 B (conservative upper bound, not a simultaneous sample). Heavy D and all proofs were serial. Accepted non-package checks each have one own Building, no Error, exit 0 and a fresh TTC.

## Nonpasses (none is a mathematical refutation)

- `A02-1`: Reserved identifier `prefix` in the dependent occurrence pattern; renamed on attempt 2. `dgamma-raw/l2r103/A02-1/L2R103ReadNativeEdgeAt/receipt.json` — `7e82e1592fc2795cb1355d7f265bd5a48f9d0c778ac702f15c595822cb266d91`.
- `B03-1`: Idris lambda syntax needed a comma between the uniqueness proof parameters; corrected on attempt 2. `dgamma-raw/l2r103/B03-1/L2R103LocateFiveBeforeBirth/receipt.json` — `c5c1ed78635e1da6501cca9c84dc1c58a14592253fccc1300064a4da7dd7fedb`.
- `C02-1`: Exit 0 but `ForcedRootInput not a data type`; added its direct defining import on attempt 2. `dgamma-raw/l2r103/C02-1/L2R103OriginalGuardRefusal/receipt.json` — `bcd7a8a7d152765d25d827f3e45dc3f0f7eaa9dd1d191a8f25d015d5c50086d1`.
- `C06-1`: Exit 0 but `PacketSpineFailure not a data type` through the candidate-result synonym; added direct imports for the exposed result types on attempt 2. `dgamma-raw/l2r103/C06-1/L2R103PhysicalDiscoveryResult/receipt.json` — `c7105c59ad25407aee81021df03a7271852759196a5c1190d27b012244bfa0ea`.

## Evidence pins

- `dgamma-raw/l2r103/START.md` — `49e24412a2bbacd64eebd41005997d884dae8ce0f9844289310ee88c1bcce819`
- `dgamma-raw/l2r103/prior-source-recon.txt` — `5c3eee791b5ccd000b26fa24eec67ce8fac6e66bff0b16fe380b5f301a00c5a6`
- `dgamma-raw/l2r103/proof-index.json` — `4798d22948436db94a02b6d98272e018a6bf58451daa8d1d66757173fd8f753a`
- `dgamma-raw/l2r103/source-blob-index.tsv` — `d1ec2722cef9ca81911ad6c0604cfcdbc7feca39c9b1f2ceb5a64c1517a40814`
- `dgamma-raw/l2r103/source-closure-review.txt` — `9f5f872f38d3ac449024afbe154597a25a632d677f980f348492b71de2ab09a3`
- `dgamma-raw/l2r103/validation.plan.txt` — `765c899c1b7314ad4e5c88de57a8d2abab29b73b59ba11cb07d50015467b1c29`
- `dgamma-raw/l2r103/validation-groups.json` — `b9c951b640610c44f3570a7c9bccbc8696bfcafc99a65eabed34f83736f8410d`
- `dgamma-raw/l2r103/validation-index.json` — `2d19191233c8258fd5f4c06946089a08407d21f6f7e3491f8f1a766ec50bb7bf`
- `dgamma-raw/l2r103/source-gate.log` — `f5c5f83dcddf08a931e30200128805d94ba125d05d2205559bb9ba5faa7d90b3`
- `dgamma-raw/l2r103/post-validation-gate.log` — `e4c543e29a05aa3f253bf659bc9e75d46c89521ec82d34dd356f2295811d414e`
- `dgamma-raw/l2r103/incremental.verify.log` — `c6c4ed9c805bef4792da8e1fdfacb5e6cb74f538de04da4629b5eaaf8d534d15`
- `dgamma-raw/l2r103/proof-pins.after-D.log` — `ca15c95497eaa198c628987799325d6c4ef1a962bfb1add69caaf0fcdac4b001`
- `dgamma-raw/l2r103/review.diff` — `0cecc9b1e81c530bd445c8a22f6752add3201a7e4081994114582117fac1fe51`
- `dgamma-raw/l2r103/d-light1/result.json` — `41bbb0e5731a41711b39a350f9cbc97671974fa8bf0b60267435576a4d00ca0d`
- `dgamma-raw/l2r103/d-light2/result.json` — `2650c08f408228bf8cdf9320bc914fb5b46989aadaf7725e7740e464762a71f6`
- `dgamma-raw/l2r103/d-light3/result.json` — `7d18aaaff193c89b5ba2aa98caaf1227f58a73a820b285dc23d548b25ad97629`
- `dgamma-raw/l2r103/d-light4/result.json` — `f6f5ce56e95a665bbc2f33b45831012958ce3235d7ffacfdb22a030cc090d767`
- `dgamma-raw/l2r103/d-heavy/result.json` — `b68f91ff9e2da807c012bac6e1b70f369b1893b247e5f0809fc3f33b5f970bcb`
- `dgamma-raw/l2r103/d-package/result.json` — `02608fc250fd0d889ae001495d8fab7f8976abffa5ac8cdeb6035585a0c5fbb5`
- `dgamma-raw/l2r103/d-package/dgamma/receipt.json` — `dc50733dc7165bafc0492237ebba4ade263e5d8ffdddd304ed262147c59754f9`
- `dgamma-raw/l2r103/O6-L2R103-AUDIT.md` — `cb244132cc3c7dbca2acbe58137099a321e7df7a666cd5e842eb37968b5b8557`

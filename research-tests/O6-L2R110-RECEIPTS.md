# L2R110 — native receipt index

Work-relative files. `proof-index.json` indexes all starts and guarded source binds; `validation-index.json` includes every validation receipt and all 207 package seed pairs; `validation-groups.json` is the prechecked import-independent partition.

| Batch | Starts | Guard GiB | Building | Peak RSS (B) | Monitor `livePeakSum` (B) | First UTC start | Last UTC terminal receipt |
|---|---:|---|---:|---:|---:|---|---|
| Proof | 25 | 18/48 | 25 | 1507721216 | 1507721216 | `2026-12-16T08:59:22.886235+00:00` | `2026-12-16T09:11:46.187347+00:00` |
| Incremental D | 20 | 18/48 | 20 | 1510768640 | 2467381248 | `2026-12-16T09:12:27.576358+00:00` | `2026-12-16T09:12:41.594322+00:00` |
| Seeded package | 1 | 18 | 0 | 252329984 | 252329984 | `2026-12-16T09:12:41.909769+00:00` | `2026-12-16T09:12:57.887709+00:00` |

Proofs serial, empirical 60–110 s caps. Validation: 90 s light, 120 s heavy; package 120 s. Heavy D was serial; light batches used up to four pairwise transitively import-independent processes. Largest conservative sum of per-target D peaks in any light group: 2,902,147,072 B. Accepted research natives: sole own Building, no Error, exit 0 and fresh TTC. Seeded package: zero Building and unchanged 207 seed pins.

## Five nonpasses

- `B02-1`: missing direct defining import of `suffixDestination`; exit 0 with Error correctly rejected. `dgamma-raw/l2r110/B02-1/L2R110ScannerCatalogSections/receipt.json` — `64c72d303ce379c5d4b5cec1c38c1515fad72e6821ab3276597f6d07be59c252`.
- `B02-2`: missing direct defining import of `reachedState`; exit 0 with Error correctly rejected. `dgamma-raw/l2r110/B02-2/L2R110ScannerCatalogSections/receipt.json` — `2d8b2478d1068b0c79333ddec285ab3d125f3eb8567c6d04a5bd53d37586910b`.
- `B04-1`: missing direct `ForcedRootInput` module in record fields; exit 0 with Error correctly rejected. `dgamma-raw/l2r110/B04-1/L2R110RankedWholeScans/receipt.json` — `78933cc49a717c411c22bc9f96073e3e265b799dd052224a210f3f47a5493996`.
- `C03-1`: classifier row was erased where the executable classifier requires it. `dgamma-raw/l2r110/C03-1/L2R110ScreenOriginalScans/receipt.json` — `35a58ae7eb373eb9fd37b3cca3b278886461d3ecd9b5e2cbe65fc85fe48c4ea1`.
- `C06-1`: omitted the direct phase read equation argument before its derived positivity proof. `dgamma-raw/l2r110/C06-1/L2R110RunCertifiedWholeRelocation/receipt.json` — `50fad332792bcc6d4e28ba5bdd6408fe452e4b5c8ed5323c684a97d75a59ac62`.

## Evidence pins

- `dgamma-raw/l2r110/PREVIOUS.md` — `3175bf2637756257a6cf1171f0346f89d9aa8255c9643ef447c5f91a39093717`
- `dgamma-raw/l2r110/start.git.log` — `7af4b4123f17ca29e5577f31f9aa106d11ae842d9ead6095114744286af8b9d5`
- `dgamma-raw/l2r110/AUTHORIZATIONS.md` — `3c92581e286e735dd980197553970878114d1a0b1875bd28bede22eb609b2205`
- `dgamma-raw/l2r110/R109-REVIEW-ADDENDUM.md` — `2b76e572c06833ea507eef3bebf721de892ebfd257592af3ef9fee2ab9674e22`
- `dgamma-raw/l2r110/NEXT-LEAD.md` — `0d478a3f6a4cf2e9e68a730cbf8b39eedf340c7271709011b20bbcf797c171a7`
- `dgamma-raw/l2r110/historic-inventory.tsv` — `eedff3f62015aadb431afe3a300ec1892c10264b4126a88d51ba028706c27ffc`
- `dgamma-raw/l2r110/scanner-closure.before.tsv` — `9fd1c7364106c85a4d68158b07fb4c7b8710f1781075186af5bbffd3fd022b1c`
- `dgamma-raw/l2r110/source-closure.tsv` — `e23c8cd14a7387e9ff23e036b146b1ad7e41ef155424b712654a95573fce697b`
- `dgamma-raw/l2r110/source-head.json` — `f5b48c20a8e51a4fb70ac2550803705981cd0f90e4524429bdc00bdfa1fce0b1`
- `dgamma-raw/l2r110/proof-index.json` — `7295deacb135ca3c4f82cb2e93e0505c05215ce9f7f64859c8815a5200903a7f`
- `dgamma-raw/l2r110/validation.plan.txt` — `57c91fb3fea3c004c824d37d7eda2cca6776f0e52f15e3a87677fd2066858560`
- `dgamma-raw/l2r110/validation-groups.json` — `8fa49266005f5f561d98b7f6fb67522d167f4f4037309101ec70924cb5fab3ef`
- `dgamma-raw/l2r110/validation-index.json` — `8b3f22649b9eab2e5e347a37422ce077675f8f71a0c3b4f065a4022da2ef9451`
- `dgamma-raw/l2r110/source-gate.log` — `c0e51f3b370a2503670d14164a7964ec9858eec1822756eb597e304850eba41a`
- `dgamma-raw/l2r110/post-validation-gate.log` — `de4252b360d0996bc076a6623c58ef243393b79c160faf21feb4bbb5f8eceb5b`
- `dgamma-raw/l2r110/incremental.verify.log` — `f4faf876d5cc1713cb3226677bbfe9ffc8dd2921624cc9ea72cbc434b3984689`
- `dgamma-raw/l2r110/proof-pins.after-D.log` — `1f0912b8e39c8afb3c247df55bdd3940d067e9b30abd5b4169c6ac040e95d8a1`
- `dgamma-raw/l2r110/review.diff` — `e4d4b35a4373a830f3154ee24195f28a4f13e7e413ccd78e7f7311677a150f45`
- `dgamma-raw/l2r110/d-package/dgamma/receipt.json` — `ae474e4cc2d09045594e08823cc6828862ea03e501056ecae689aa5e24feac58`
- `dgamma-raw/l2r110/O6-L2R110-AUDIT.md` — `37f2e77b536c12cb09f5952cc5d71788400a989f2e417add71ab22be5940b938`

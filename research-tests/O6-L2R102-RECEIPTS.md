# L2R102 — native receipt index

Work-relative paths. `proof-index.json` indexes exact candidate bytes, receipts, output, resource traces and binds. `source-blob-index.tsv` couples the six current source blobs to matching proof and validation pins. `validation-index.json` indexes all D/package receipts; the package receipt pins all 207 seed pairs.

| Batch | Starts | Guard GiB | Building lines | Peak RSS (B) | Recorded monitor livePeakSum (B) | First UTC start | Last UTC terminal receipt |
|---|---:|---|---:|---:|---:|---|---|
| `proof` | 11 | 18 / 48 | 10 | 1,582,579,712 | 1,582,579,712 | `2026-12-16T04:32:20.874938+00:00` | `2026-12-16T04:56:46.309594+00:00` |
| `d-light` | 1 | 18 | 1 | 324,993,024 | 324,993,024 | `2026-12-16T04:57:30.092789+00:00` | `2026-12-16T04:57:45.124588+00:00` |
| `d-heavy` | 5 | 48 | 5 | 1,584,087,040 | 1,584,087,040 | `2026-12-16T05:02:16.022918+00:00` | `2026-12-16T05:02:22.554282+00:00` |
| `d-package` | 1 | 18 | 0 | 252,329,984 | 252,329,984 | `2026-12-16T05:02:33.015262+00:00` | `2026-12-16T05:02:49.173244+00:00` |

All batches serial (`jobs=1`); proof caps 60–90 s light and 150 s heavy, D caps 90 s light and 150 s heavy, package cap 120 s. Heavy monitor queue waits are outside those native elapsed times. Caps/attribution checked per process; all accepted non-package checks have one own Building, no Error, exit 0 and a fresh TTC. Peak figures are the recorded receipts, not an estimate of concurrent aggregate usage.

## Nonpasses (none is a mathematical refutation)

- `A01-1`: 60 s timeout; no Building or compiler diagnostic. Explicit boundary states and individually typed word steps passed on attempt 2. `dgamma-raw/l2r102/A01-1/L2R102ReadOriginalCells/receipt.json` — `02a61da990f25d4091c300784726cbc1b5d89c5436e6bf4658c514f955d8cdb7`.
- `B02-1`: Opaque `composeRelocation` child projection did not convert; replaced only under recorded house authorization. `dgamma-raw/l2r102/B02-1/L2R102ComposeObservedRelocation/receipt.json` — `df0846a5f179f09301d4c3943783bf999df7f75d0f281e5d6383aeae8ddef669`.
- `B03-1`: A constructor pattern could not refine projected `cutSuffix`; generalized local read at the literal trail/core indices. `dgamma-raw/l2r102/B03-1/L2R102AssembleScreenedRelocation/receipt.json` — `43cb015b92ef484d0a0f303b6c6ef55e24171892c6b7619b6cfa9955de4af444`.
- `B03-2`: Exit 0 but Error: direct import for `observedChild` absent; rejected by output guard. `dgamma-raw/l2r102/B03-2/L2R102AssembleScreenedRelocation/receipt.json` — `51d56c19435039137aa2a07d42656661b3f03b2897e13760fee5888c3c769b41`.
- `C01-1`: Direct import of the defining `L2R26WordBirth` module for `nativeTrailOfChain` absent. `dgamma-raw/l2r102/C01-1/L2R102RunCertifiedRelocation/receipt.json` — `c0db53fafba096ea3c9026ceda67041a944f08668309dd1328f377d174e199b2`.

## Evidence pins

- `dgamma-raw/l2r102/START.md` — `f735e92e5dcf6e9e793637fb5fb45e9ee26e434b5fbfb41842e3c6256e0b7a04`
- `dgamma-raw/l2r102/PRIOR-REVIEW.md` — `aa2556a7dc7283b8f399d2fc2c2044643a186863a6ec574f9a79f38eec8c3d1f`
- `dgamma-raw/l2r102/B02-AUTHORIZATION.md` — `69cc53ed3e8c63f2bf33ff6d6d05cc8113624b6fef7e99a48ace1c04bb073685`
- `dgamma-raw/l2r102/proof-index.json` — `d596205494e39d7c47d379ecfbeed7c8c2c81a2adce6f27fb05fdbe2bab37fcd`
- `dgamma-raw/l2r102/source-blob-index.tsv` — `d936207b96ac7be010ec63fdf599d25a9ffa1850aef3a075ea203aec66144360`
- `dgamma-raw/l2r102/source-closure-review.txt` — `b91e1d292fe2a37782b337178d6c62efbd3052e62aecc8502bbad5494749f1a3`
- `dgamma-raw/l2r102/validation.plan.txt` — `46c403ca2548bf52bcc910475bc25f8a2cc9962d150ea2040633617c8d72dd21`
- `dgamma-raw/l2r102/validation-groups.json` — `a0f32060b2493b74a34c26fb6dc7b33a0978a6434b296c0f79850e23817f6015`
- `dgamma-raw/l2r102/validation-index.json` — `f6ce566dfa3d58eb3647b02eed263c9a6bb728092c664b88b00dba6d38023d92`
- `dgamma-raw/l2r102/source-gate.log` — `a1d4bcbd5ad2f0852c9a743ee60ce9875493ac4f60fd9b2f387a5fce4874e97a`
- `dgamma-raw/l2r102/post-validation-gate.log` — `d868140437bf5f3d70183d447528b007e1fe45c2abac33a6d7b704990b01a0fe`
- `dgamma-raw/l2r102/incremental.verify.log` — `ec77591ba9a40d173bb0f9a9e2c7d34594b15ae97f3d68db2adeb3d36713a74b`
- `dgamma-raw/l2r102/proof-pins.after-D.log` — `a5766c580913c0e390f9ad1b5e0f8e1a6f60f0bf646ec545a4272c10be39ea38`
- `dgamma-raw/l2r102/review.diff` — `bb140af489c1979929bda86e022ca70778ca44e14fbc22eaa4dcec5c15898d4d`
- `dgamma-raw/l2r102/d-light/result.json` — `71f3e38699d2610336bd05d4fca1be2f89af45e85ca3fc90cfc9b04d148d69df`
- `dgamma-raw/l2r102/d-heavy/result.json` — `4427cb458768a0af8c54b96b07a51f535db05ec03ca95919ae7dc6dfb4a23c40`
- `dgamma-raw/l2r102/d-package/result.json` — `80c3a1a3ed4d3937d3d8abbb04f989875ab89ae646aa40450aeee7aa9c387614`
- `dgamma-raw/l2r102/O6-L2R102-AUDIT.md` — `591f5bf6ab08e7aaff6f778a6ff815d53eafe67704aef74e898f3701e86a2f6a`

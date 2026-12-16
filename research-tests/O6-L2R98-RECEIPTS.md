# L2R98 — receipt index

Work-relative paths. `proof-index.json` indexes the exact candidates, source/TTC pins, receipt/log/RSS digests, and guarded binds. `source-blob-index.tsv` couples the 20 current blobs to their proof and validation receipts. `validation-index.json` contains exact D targets and the 207 package seed pairs.

| Batch | Natives | Jobs cap | Guard GiB | Own Building | Peak RSS (B) | Recorded monitor `livePeakSum` (B) | First start UTC | Last end UTC |
|---|---:|---:|---|---:|---:|---:|---|---|
| `proof` | 24 | 1 | 18 / 48 | 24 | 335,413,248 | 335,413,248 | `2026-12-16T02:15:25.053837+00:00` | `2026-12-16T02:27:07.474135+00:00` |
| `d-light` | 18 | 1 | 18 | 18 | 320,274,432 | 320,274,432 | `2026-12-16T02:27:55.274407+00:00` | `2026-12-16T02:28:05.637909+00:00` |
| `d-heavy` | 2 | 1 | 48 | 2 | 335,249,408 | 335,249,408 | `2026-12-16T02:28:47.085182+00:00` | `2026-12-16T02:28:48.599235+00:00` |
| `d-package` | 1 | 1 | 18 | 0 | 252,329,984 | 252,329,984 | `2026-12-16T02:28:48.929807+00:00` | `2026-12-16T02:29:05.030164+00:00` |

All batches serial. Caps: 60 s light; 150 s declared-heavy; 120 s seeded package. The recorded `livePeakSum` is the stored monitor field, not a separately measured concurrent maximum. The D-heavy monitor recorded waiting for a prior heavy monitor before its own native start (see timestamps above); no dependency rebuild or cache refresh. Both package streams empty.

## Proof rejects (retained; not refutations)

| Attempt | Disposition | Receipt path / SHA-256 |
|---|---|---|
| `A01-1` / exit 1 | Opaque registry projection in point lookup (matched both state/context constructors in A01-2). | `dgamma-raw/l2r98/A01-1/L2R98ChildHeadReads/receipt.json` `f7ee5b09e3a57f012b0d3221a4a041761053a26c78104972251aa35ae44dcc03` |
| `A06-1` / exit 0 | Exit 0 but Error: missing direct NativeRetireAt import. | `dgamma-raw/l2r98/A06-1/L2R98RestoreRetireHead/receipt.json` `57799cac92910d822ff5f4f8561ad82d504ea4f00563cd9d257141d68c7af5d4` |
| `A06-2` / exit 0 | Exit 0 but Error: missing direct Data.List.Elem import. | `dgamma-raw/l2r98/A06-2/L2R98RestoreRetireHead/receipt.json` `5a72b93cf02dbfca15a4098fb64a8d6bcd51892f23ccc84dded0a3c4c00295a6` |
| `C07-1` / exit 1 | Pattern matched an erased Subset certificate at runtime; C07-2 uses projections only in the erased result. | `dgamma-raw/l2r98/C07-1/L2R98RestoreAgainstActualLateRoot/receipt.json` `43fa2a11a1039fcf3df849bf8948085786e8dd726799dd6657b3e2ffefdbfa95` |

All successful proof and validation receipts contain exactly one own Building line and no Error. The seeded package contains zero Building lines. No supersessions.

## Exact evidence pins

- `dgamma-raw/l2r98/PRIOR-ACCEPT.md` — `bbf04693a622ba9edb911e2e8c841744b9d3201a8c89cf8c88204dc5db51688b`
- `dgamma-raw/l2r98/NEXT-NATIVE-RESTORATION.md` — `3f09269ddb3833a037b6ffd8916c6bc4c8b901bc7586284d9d8968408d1d3f06`
- `dgamma-raw/l2r98/O6-L2R98-AUDIT.md` — `f494a221ab60df9fc5219be41829a95153d5636f28ad1c9e1d3aeecb3b1a0ed6`
- `dgamma-raw/l2r98/range-summary.json` — `4f94105f4bb825f862412a4b05c74ec1285dfa326be0b581bec1e4b16f8a00ce`
- `dgamma-raw/l2r98/source-closure-review.txt` — `561dd5f2a67b7684f55bf5b06c2416dbad31e82d4b92d3e23ebe075df926bf74`
- `dgamma-raw/l2r98/source-blob-index.tsv` — `4de318c57b37f4264d976463eca625d4052c5c9b307e104e6ff0930dc69f3971`
- `dgamma-raw/l2r98/proof-index.json` — `688203b0ddd97bb287178c96fbfff162e73255137272af566a7e2ff600ca517d`
- `dgamma-raw/l2r98/proof-pins.after-D.log` — `66f4bfa37773e66f01524c74d145f65d72cbdd5567457f650af6f7cef65b1ce0`
- `dgamma-raw/l2r98/validation.plan.txt` — `bdcfe40ca2ae9fa4cf070d79664121f42013d8506b947cf2dbc983ab59c10f83`
- `dgamma-raw/l2r98/validation-groups.json` — `6baf36291f654d7f08cd27144c07abf08df76624fb14ad5ac90f190fe2b6df95`
- `dgamma-raw/l2r98/validation-index.json` — `1867bba8eec980e5431259ba0c89c9a4b8719d597c4fb700b8286aea5a921b44`
- `dgamma-raw/l2r98/final-source-gate.log` — `0916fad4ea82487befdeeef4047f869f9885a2cf7f0350411a71ac8e86eb0472`
- `dgamma-raw/l2r98/post-validation-gate.log` — `5ca734212824092b6aa17d53552c5af0d52f3060232c531af609787e56dad538`
- `dgamma-raw/l2r98/incremental.verify.log` — `b914a6897a77bc80f3cfaa229a126741be8a558ff969e14369db6162751191e2`
- `dgamma-raw/l2r98/d-light/result.json` — `c867753f3cddadee4caf683978be6d31d9b7f7ed9d255028fc0fbfc4cdaab0b7`
- `dgamma-raw/l2r98/d-light.monitor.log` — `bd6ffd8f88df74e0c5707c2da41b0d56b8e194ccb85b2723aca56114fa404603`
- `dgamma-raw/l2r98/d-heavy/result.json` — `52a0477f5327a00a1344814a5a286a3aa87eb7020b111adff1c297fe5f942be9`
- `dgamma-raw/l2r98/d-heavy.monitor.log` — `369aee8d3f8f2220ada62fa2eec340534a5e48306043b4299f1a5bad5ea7986b`
- `dgamma-raw/l2r98/d-package/result.json` — `b6029303ac4b32656b6774a77bc97bcd4387896088fb8a0b2d7e848838ae7821`
- `dgamma-raw/l2r98/d-package.monitor.log` — `7cf8bc4b3b9e0e480c93a847445217f84d72f4def13e7acaa963f9106dc69edf`

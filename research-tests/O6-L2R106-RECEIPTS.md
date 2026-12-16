# L2R106 — native receipt index

Work-relative paths. `proof-index.json` pins every proof candidate, receipt, raw stream, RSS and guarded bind; `source-blob-index.tsv` couples the final source Git blob and native pins. `validation-index.json` pins validation streams and all 207 package seed pairs.

| Batch | Starts | Guard GiB | Building | Peak RSS (B) | Monitor `livePeakSum` (B) | First UTC native start | Last UTC terminal receipt |
|---|---:|---|---:|---:|---:|---|---|
| `proof` | 38 | 18/48 | 38 | 1788854272 | 1788854272 | `2026-12-16T07:02:05.006279+00:00` | `2026-12-16T07:16:44.650703+00:00` |
| `d-light1` | 4 | 18 | 4 | 282230784 | 282230784 | `2026-12-16T07:17:27.293838+00:00` | `2026-12-16T07:17:27.921218+00:00` |
| `d-light2` | 4 | 18 | 4 | 281149440 | 281149440 | `2026-12-16T07:17:28.224101+00:00` | `2026-12-16T07:17:28.751480+00:00` |
| `d-light3` | 4 | 18 | 4 | 268091392 | 268091392 | `2026-12-16T07:17:29.059882+00:00` | `2026-12-16T07:17:29.552933+00:00` |
| `d-light4` | 2 | 18 | 2 | 274563072 | 274563072 | `2026-12-16T07:17:29.857386+00:00` | `2026-12-16T07:17:30.335800+00:00` |
| `d-heavy1` | 6 | 48 | 6 | 1491091456 | 1491091456 | `2026-12-16T07:17:30.670779+00:00` | `2026-12-16T07:17:36.845592+00:00` |
| `d-heavy2` | 6 | 48 | 6 | 1526644736 | 1526644736 | `2026-12-16T07:17:37.193628+00:00` | `2026-12-16T07:17:45.079200+00:00` |
| `d-heavy3` | 6 | 48 | 6 | 1815822336 | 1815822336 | `2026-12-16T07:17:45.448729+00:00` | `2026-12-16T07:17:55.077269+00:00` |
| `d-package` | 1 | 18 | 0 | 252329984 | 252329984 | `2026-12-16T07:18:04.971735+00:00` | `2026-12-16T07:18:20.983010+00:00` |

Proof caps: 60 s light and 150 s heavy; D caps: 90 s light and 150 s heavy; package cap: 120 s. Light D groups `4/4/4/2` were pairwise transitively import-independent before launch. The largest sum of final per-target peaks in a light group was 1,043,595,264 B (conservative, not a simultaneous sample); the monitor `livePeakSum` alone is not that sum. Heavy D and all proofs were serial. Accepted non-package checks each have one own Building, no Error, exit 0 and a fresh TTC.

## Nonpasses

- `A04-1`: Rigid head in the erased absence helper; fixed by equality transport on the head action. `dgamma-raw/l2r106/A04-1/L2R106ScanFiveWord/receipt.json` — `7be2f3aff1bd5a5f7560399fdf967d5516f1ff315314c08e64a37d0b5bbf5345`.
- `A08-1`: Missing direct `L2R75NativeRequests` definition; compiler exit 0 with Error, rejected. `dgamma-raw/l2r106/A08-1/L2R106DiscoverRawFive/receipt.json` — `7aa250ea06310a61834242912ac4750c986d2a60ceade7a009018a6eca1ed81a`.
- `B06-1`: Missing direct `NoRawFive` import at constructor conversion; added it and `FoundFive`. `dgamma-raw/l2r106/B06-1/L2R106IterateFromRawFive/receipt.json` — `9fb49a83a45924e14ec41887c4bcf58f8957cecd0f1958c1bc8204b219a3a74e`.
- `C10-1`: Optional `BoundedRequests` result family did not convert to R105’s pair. `dgamma-raw/l2r106/C10-1/L2R106RunBounds/receipt.json` — `e25d0fb94ad97c8895a1aea7e21577b5d10b553bb320c9bf5c6150abadb62d76`.
- `C10-2`: Explicit request/terminal and defining imports did not resolve that family conversion. `dgamma-raw/l2r106/C10-2/L2R106RunBounds/receipt.json` — `4ed308651855396bc43e33afb5b55026a723ee94af86e0e0326fbd9ade861298`.
- `C10-3`: An explicitly typed local pair still failed to convert at the `BoundedRequests` result; exhausted and reverted. `dgamma-raw/l2r106/C10-3/L2R106RunBounds/receipt.json` — `8b30656878770f6ba1c93de2500b698805d3ee3ca05160ab7df8e660cba40cb6`.

The B05 compiler-free closure assertion did not launch a native (separate `B05-PREFLIGHT.md`). No nonpass is a mathematical refutation. No prior exhausted seam was retried.

## Evidence pins

- `dgamma-raw/l2r106/START.md` — `152e6ee961ce7ebf3fb216febb81ac983b5ea9e0101e647d3f60dce6836981cc`
- `dgamma-raw/l2r106/L2R105-P2-ADDENDUM.md` — `e8e8434f95eb7ff888ed5b9d4051beafa53c85248d817f12b3626bf8eea99af8`
- `dgamma-raw/l2r106/historic-source-inventory.tsv` — `d96e6a85cb923050f90e9a84bb8bf16cade52e92c7a7a36c16c33654ae6548ca`
- `dgamma-raw/l2r106/B05-PREFLIGHT.md` — `57154a141f3fdeea4993565a051976cf719b198367c3ebaa648846d6ddba27ce`
- `dgamma-raw/l2r106/C10-EXHAUSTED.md` — `45c26f26b1d45d3f3517fadc42fdf5cb66bf60d201711b8cf40d40eb73417f11`
- `dgamma-raw/l2r106/source-head-tree.txt` — `0d33537a42317204b08271419943c5ab47c4611ee38a9ef9fc3177fb41620876`
- `dgamma-raw/l2r106/source-closure.tsv` — `1daa3a520dbe1a6216f90fa89525e47da7219c4080bc84791b10639cba845a8c`
- `dgamma-raw/l2r106/proof-index.json` — `55980d5a700b5312c0fa5b8b7b3be4b117e96d7bbdb2165f2a36d907856e81a5`
- `dgamma-raw/l2r106/source-blob-index.tsv` — `f3880729fdf7b1d3fee76b3d951b591026658bd48e26633ab52ad21e0b274c88`
- `dgamma-raw/l2r106/validation.plan.txt` — `1c6ee40f052e3af7cc929deb02a81522b55638a2864ad6ba9caa069dcd56cfe7`
- `dgamma-raw/l2r106/validation-groups.json` — `a48296ae55af1a4984b955a28fa40e348fa4d793ea05c795b35832b7b175ad38`
- `dgamma-raw/l2r106/validation-index.json` — `2c237f424f6efa07784074f1d32286ff7e0e47e322fb8a7cf3fa13fd4a4e619d`
- `dgamma-raw/l2r106/source-gate.log` — `31ad2cae029b2b3c4ce72841f2ea46b79328022e4bf8cc84ce44dd41e7aa145d`
- `dgamma-raw/l2r106/post-validation-gate.log` — `61443a294eb56b0587877fbdd858fc9ff5633aaeb81d4b0ade08a40671fbc269`
- `dgamma-raw/l2r106/incremental.verify.log` — `9cddc13787bfb078d97152d6b8f85ae7eba3c18d53d20b09fe45094bc2555f05`
- `dgamma-raw/l2r106/proof-pins.after-D.log` — `fc84104afa6e43a51983e8f8230a427bd7024ee38708d011f09ae1a277b077cf`
- `dgamma-raw/l2r106/review.diff` — `4db3589cbe651e7325c76555f3a545f2b089b1861d8caeeff6758d25623d8222`
- `dgamma-raw/l2r106/O6-L2R106-AUDIT.md` — `21aab47f7bcbf236a9571bf946df4cd5f9fdb07cd9570036f6426dab749114d4`
- `dgamma-raw/l2r106/d-package/dgamma/receipt.json` — `38a70b4f3692ad390e35568f100fe3b37c87d5d477881fca35eded296413d8b0`

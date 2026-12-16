# L2R104 — native receipt index

Work-relative paths. `proof-index.json` indexes exact candidate bytes, receipts, output streams, RSS traces and guarded binds. `source-blob-index.tsv` couples every source Git blob to both matching proof and validation pins. `validation-index.json` indexes D/package receipts; the package receipt pins all 207 seed pairs. The monitor-reported `livePeakSum` column is not an independently measured simultaneous maximum.

| Batch | Starts | Guard GiB | Building lines | Peak RSS (B) | Monitor `livePeakSum` (B) | First UTC native start | Last UTC terminal receipt |
|---|---:|---|---:|---:|---:|---|---|
| `proof` | 42 | 18/48 | 42 | 1,562,427,392 | 1,562,427,392 | `2026-12-16T05:51:14.183989+00:00` | `2026-12-16T06:12:27.132962+00:00` |
| `d-light1` | 4 | 18 | 4 | 258,801,664 | 258,801,664 | `2026-12-16T06:13:29.150708+00:00` | `2026-12-16T06:13:29.598951+00:00` |
| `d-light2` | 4 | 18 | 4 | 284,246,016 | 284,246,016 | `2026-12-16T06:13:36.431334+00:00` | `2026-12-16T06:13:36.958897+00:00` |
| `d-light3` | 4 | 18 | 4 | 281,968,640 | 281,968,640 | `2026-12-16T06:13:43.658899+00:00` | `2026-12-16T06:13:44.201960+00:00` |
| `d-light4` | 4 | 18 | 4 | 286,605,312 | 286,605,312 | `2026-12-16T06:13:50.927656+00:00` | `2026-12-16T06:13:51.435272+00:00` |
| `d-light5` | 3 | 18 | 3 | 281,870,336 | 281,870,336 | `2026-12-16T06:13:58.334974+00:00` | `2026-12-16T06:13:58.808978+00:00` |
| `d-heavy` | 12 | 48 | 12 | 1,562,345,472 | 1,562,345,472 | `2026-12-16T06:14:05.029753+00:00` | `2026-12-16T06:14:18.566131+00:00` |
| `d-package` | 1 | 18 | 0 | 252,329,984 | 252,329,984 | `2026-12-16T06:14:27.894341+00:00` | `2026-12-16T06:14:43.829433+00:00` |

Proof caps: 60 s light and 150 s heavy; D caps: 90 s light and 150 s heavy; package cap: 120 s. Heavy queue waits precede native starts (timestamped native receipt windows, no cross-lane signalling). Light D jobs `4/4/4/4/3` were checked pairwise transitively import-independent before launch. The largest sum of final per-target peaks in any light group was 1,047,724,032 B (a conservative upper bound, not a simultaneous sample). Heavy D and all proofs were serial. Accepted non-package checks each have one own Building, no Error, exit 0 and a fresh TTC.

## Nonpasses (none is a mathematical refutation)

- `A02-1`: Explicit element type missing under `%unbound_implicits off`. `dgamma-raw/l2r104/A02-1/L2R104WordAt/receipt.json` — `c53cbf9b614bfbe8aa51cf32575e38ea0ce4fb3ad1abf4ae0c986b5fc312879c`.
- `A07-1`: Local endpoint written as an implicit placeholder instead of the original endpoint `z`. `dgamma-raw/l2r104/A07-1/L2R104OriginalActionWord/receipt.json` — `2c4bdceaed441fbbd7cfd59f82be9a627c2faff81443fd95c5aa2c8122d021ab`.
- `A09-1`: Exit 0 but missing direct defining import of `suffixDestination`. `dgamma-raw/l2r104/A09-1/L2R104RelocatedActionAt/receipt.json` — `acddebe8a3d87eba3846ce9db2762e9e7914b4ecb8cad97c5103be4b6c00a643`.
- `A09-2`: Exit 0 but missing direct defining import of `removalState`; packet definitions imported on attempt 3. `dgamma-raw/l2r104/A09-2/L2R104RelocatedActionAt/receipt.json` — `459459efbf5650d0723a8e8407837005078b3705098320229b31fdbf6c845d24`.
- `B03-1`: Dependent as-pattern did not convert to the stored `Fired` constructor in the lifted occurrence. `dgamma-raw/l2r104/B03-1/L2R104LocateActionWord/receipt.json` — `acc77f46079aa3e9a6d97e02a3525b9cb09dc1b8c66af19c02469de080227f38`.
- `C01-1`: Tried to `case` on an erased impossible equation; replaced with an impossible clause on the observed `Nothing`. `dgamma-raw/l2r104/C01-1/L2R104ObserveCheckedTarget/receipt.json` — `39e8fbb44637fc05afef8ab74682664947423879b15bcee3ae91b74f11c394f6`.
- `C02-1`: Two independently named endpoint binders unified in the empty tape case; one made a wildcard. `dgamma-raw/l2r104/C02-1/L2R104RecoverAvailability/receipt.json` — `bdb1b1f0f907d9496d5f1fbe12089587cff4e002cf98ef394129b0827d7506b9`.
- `C02-2`: Runtime pattern match on erased `Refl` rejected; actual observed `Val` transported with `reindex` on attempt 3. `dgamma-raw/l2r104/C02-2/L2R104RecoverAvailability/receipt.json` — `08aa491467efabc5ef6956216b96b32b762f8005af9b7d3fa884b145805c1bf2`.
- `C05-1`: `replace` motive needed an eta-expanded tape lambda for `AvailabilityTrace`’s quantity-0 index. `dgamma-raw/l2r104/C05-1/L2R104ReachedAvailability/receipt.json` — `df3d0d146fafae7c91e65d25c6a9c94f2a09a5ed1af75e09a8ba8d4cf1b27c8c`.
- `C09-1`: Parser rejected the success clause with a reserved proof binder. `dgamma-raw/l2r104/C09-1/L2R104DiscoverWithFollowup/receipt.json` — `1567abdaa27ad4764bd232222ab1732f87e6142307204d73c35eabe32f0c60c2`.
- `C09-2`: Dependent success pattern rebound the known original tape; third attempt uses a wildcard and reads the old word from the nested certificate tuple. `dgamma-raw/l2r104/C09-2/L2R104DiscoverWithFollowup/receipt.json` — `4c478c117801cd123e4ba5847fb0cb64119f0cc21d711d38e760328d94a8e43f`.

## Evidence pins

- `dgamma-raw/l2r104/accept-and-clock.md` — `5d9b5a3bbd61134cf0fb4c2e5569221e223e3e60dd5917a051b9e0d15aa78bab`
- `dgamma-raw/l2r104/l2r103-review-close.md` — `60f35fda7ae540015fe6c903a1b20ff1778e397ed6c8cfdf772506e1970c4329`
- `dgamma-raw/l2r104/l2r72-103-source-inventory.tsv` — `c93a80ac071652317fc03bec6d06b0325163e7317f3c2b00b9d417676b14e5aa`
- `dgamma-raw/l2r104/prior-source-closure.tsv` — `afd7c9cfa3ca76d17992ff9c19d8256fd6d7a494ef81f3b5a65aa1ecff1fe85d`
- `dgamma-raw/l2r104/proof-index.json` — `75cd49f9f1d3f2d50b9251f903e3eaaec98c66b2d2694601569519a2517c6fcd`
- `dgamma-raw/l2r104/source-blob-index.tsv` — `8f7aac93bfb09d89cbe918d7bea7a0c6f9a293f9bc5f0248c8519fdee6e34a33`
- `dgamma-raw/l2r104/source-closure.tsv` — `bc66f240f90125f50e812fc8fdfc9f3b455fe3ccb937f702fd21a64910a78f97`
- `dgamma-raw/l2r104/validation.plan.txt` — `36a5d0b7c79d46e1472ee525541826ff57ebbb3d2c0b0d69caf5a3f6f9657fef`
- `dgamma-raw/l2r104/validation-groups.json` — `d71226dd5ba583f5ceaad41446da967cc4094f8084ee251f4029d573e1cc8ec9`
- `dgamma-raw/l2r104/validation-index.json` — `0b5814d10721c7ece82db3b29c406a3a2fc04e5389455bac72522cdd1377cf46`
- `dgamma-raw/l2r104/source-gate.log` — `6087a1370dfb5531ef091ffdcd21aa457ae5d4d71b85870b6a569e8205250e14`
- `dgamma-raw/l2r104/post-validation-gate.log` — `2149ee5c239a01d6f953ea4cfdb3f62c1b90f4fbee8bbfde691e6db54d32977d`
- `dgamma-raw/l2r104/incremental.verify.log` — `642dfaac82419dbb2bf1ab4596a90659638ba14e67773d2a1e32fd03c9c4e20a`
- `dgamma-raw/l2r104/proof-pins.after-D.log` — `b5a555058846af50095b2518de11e7fe03284e39f1ed6509598d929366198406`
- `dgamma-raw/l2r104/review.diff` — `6e6df2ec22fa13ee483c634afba17da911e6bd27c0e0638617ae5aa7a4663bd2`
- `dgamma-raw/l2r104/d-package/dgamma/receipt.json` — `cf22ccb058e69461ba87261873ec07edaa2a0b580d7debdc7aa9ec0281923ce8`
- `dgamma-raw/l2r104/O6-L2R104-AUDIT.md` — `8a1e3cfae2397043c5738202b6d0fb42a5de004aadb4d660d0697576acfcedff`

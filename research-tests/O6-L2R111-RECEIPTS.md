# L2R111 — native receipt index

Work-relative files. `proof-index.json` indexes all starts and guarded binds; `validation-index.json` contains the exact validation receipts and all 207 package seed pairs; `validation-groups.json` is the prechecked partition.

| Batch | Starts | Guard GiB | Building | Peak RSS (B) | Monitor `livePeakSum` (B) | First UTC native start | Last UTC native terminal |
|---|---:|---|---:|---:|---:|---|---|
| Proof | 20 | 18/48 | 20 | 1455063040 | 1455063040 | `2026-12-16T09:18:38.755228+00:00` | `2026-12-16T09:28:09.361020+00:00` |
| Incremental D | 15 | 18/48 | 15 | 1455079424 | 2759770112 | `2026-12-16T09:29:17.921918+00:00` | `2026-12-16T09:29:48.001981+00:00` |
| Seeded package | 1 | 18 | 0 | 252329984 | 252329984 | `2026-12-16T09:29:56.285978+00:00` | `2026-12-16T09:30:12.230013+00:00` |

Proofs serial; 60–110 s native caps. Validation: 90 s light, 120 s declared-heavy and package. Heavy D was serial; light batches used up to four pairwise transitively import-independent processes. Largest conservative sum of per-target D peaks in a light group: 2,768,306,176 B. Accepted research natives each had one own Building, no Error, exit 0 and fresh TTC. The package had zero Building and unchanged 207 seed pins.

## Five nonpasses

- `A03-1`: Dependent old-head pair did not elaborate at the neutral cut index. `dgamma-raw/l2r111/A03-1/L2R111RunPayloadAfterStart/receipt.json` — `d0cc5e2d0dc7c0f36a4e6c168223b548a324a1ffc3048fc903d61e63b9b82e67`.
- `A03-2`: An explicit head ordinal alone did not identify that cut with the matched packet; A03-3 carries the exact tape equation. `dgamma-raw/l2r111/A03-2/L2R111RunPayloadAfterStart/receipt.json` — `da36f5c40d8aba79c5e942ca57ac70fdcca8b8cd405635425256bf66ba900b88`.
- `B06-1`: Missing direct `OriginalScannerRefusal` import; exit 0 with Error was rejected. `dgamma-raw/l2r111/B06-1/L2R111RunCertifiedPayloadWhole/receipt.json` — `daad0cc2f40ebbb39757a7adb3023e200e5f3e07439ce20ccfce34f71ee73dd2`.
- `B06-2`: Missing direct `ForcedOnTrace` import; exit 0 with Error was rejected. `dgamma-raw/l2r111/B06-2/L2R111RunCertifiedPayloadWhole/receipt.json` — `7f97c0391076d83a8c75e08c47f21b9a6200456dd8f6b65b277b101c68fc2732`.
- `C04-1`: Original refusal type missing from the direct defining imports; exit 0 with Error was rejected. `dgamma-raw/l2r111/C04-1/L2R111RequestedPayloadResult/receipt.json` — `ebdfe091773106e4d613f6aafc1431bc02a2dc61dddf163499ed6807e99d48dc`.

## Evidence pins

- `dgamma-raw/l2r111/INTAKE.md` — `dad9d1f80a9f12357c725551690bdb14842e95ca458f00797932bd939bf26f5b`
- `dgamma-raw/l2r111/historic-inventory.tsv` — `68594ba28c8d085747dbe2277d45641155cc51d3acd58139f57256ecb7f61efe`
- `dgamma-raw/l2r111/input-closure.tsv` — `8a3d486b647955ee4f0efb19944a6cbf26a908fddb5cf1fbfc2bdbf96282ee47`
- `dgamma-raw/l2r111/source-head.json` — `a6ee0c1bff577752fac42cad8acec486b7bf538865e1b5bb4411408c752ac597`
- `dgamma-raw/l2r111/source-closure.tsv` — `84503624f9f15ef8c1069cbe3ff54b952995da44429cec1589813c13ea229c28`
- `dgamma-raw/l2r111/proof-index.json` — `70e73bc5fac6e8bc50a523c89c85a16915eab82f506ff63886bacf80bc99bc54`
- `dgamma-raw/l2r111/validation.plan.txt` — `4ceb970edac00325a0cdb1843eeb40f9431c4a3e093dcb0d6546f030545201b6`
- `dgamma-raw/l2r111/validation-groups.json` — `e2e68a02c884b532e1e6741bb63d754fa30ebde67df945cfa2cb6da499cb0639`
- `dgamma-raw/l2r111/validation-index.json` — `c83418d634f63b3c46942a995ff549d36f3da857358abe35d12acbef0977e439`
- `dgamma-raw/l2r111/source-gate.log` — `8238266d81aa00b1be3b641b7a27212927014d7bbc0e657574fcd953b1b2d1d3`
- `dgamma-raw/l2r111/post-validation-gate.log` — `f2cd8220d85aef7f84016ffd23a4eb42b9372b119abf43e3ea3b20ff3e1e790d`
- `dgamma-raw/l2r111/incremental.verify.log` — `3d093e37adb6b6a8e747d9291d86a0dbcae41472cb22557894fbb0ab403a6032`
- `dgamma-raw/l2r111/proof-pins.after-D.log` — `10ab3ecbfcd4b9632dada3f7ec804b76e86de93effa163393ba7c730c488a2ec`
- `dgamma-raw/l2r111/review.diff` — `688dc309c4522971024a7e6307f64a67b21a91994419b9ce6b9138e8acb73b0e`
- `dgamma-raw/l2r111/d-package/dgamma/receipt.json` — `cc0745e4ee679603df41cbae435f1aea833d153db6276a831d080b655c238f60`
- `dgamma-raw/l2r111/O6-L2R111-AUDIT.md` — `e801dcfbd2d920737619c29d247132b30b97230643bbcd1b7b6654be270c0a23`

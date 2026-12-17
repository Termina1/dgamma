# L2R95 — receipt index

Work-relative paths. `proof-index.json` indexes exact candidates, source/TTC pins, receipt/log/RSS digests, and guarded bind dispositions. `source-blob-index.tsv` couples the 19 source blobs to matching proof and D receipts; `validation-index.json` includes all 207 package seed pairs.

| Batch | Natives | Jobs cap | Guard GiB | Own Building | Peak RSS (B) | Recorded monitor `livePeakSum` (B) | First start UTC | Last end UTC |
|---|---:|---:|---|---:|---:|---:|---|---|
| `proof` | 25 | 1 | 18 / 48 | 25 | 1,405,239,296 | 1,405,239,296 | `2026-12-16T01:08:42.442205+00:00` | `2026-12-16T01:18:37.204072+00:00` |
| `d-light` | 4 | 1 | 18 | 4 | 280,936,448 | 280,936,448 | `2026-12-16T01:19:06.798788+00:00` | `2026-12-16T01:19:08.531157+00:00` |
| `d-heavy` | 15 | 1 | 48 | 15 | 1,419,116,544 | 1,419,116,544 | `2026-12-16T01:19:08.880362+00:00` | `2026-12-16T01:19:20.290709+00:00` |
| `d-package` | 1 | 1 | 18 | 0 | 252,329,984 | 252,329,984 | `2026-12-16T01:19:20.625759+00:00` | `2026-12-16T01:19:36.728160+00:00` |

All batches serial. Native caps: 60 s light; 150 s declared-heavy; separate seeded package 120 s. “Recorded monitor `livePeakSum`” is a stored per-receipt field, not an independently measured concurrent maximum. The B09-2 monitor recorded a wait for older heavy monitor PID 95573 before launch; no signals or cross-lane scheduling action. Both package streams were empty. No dependency rebuild or cache refresh.

## Proof rejects (all retained; not refutations)

| Attempt | Disposition |
|---|---|
| `B05-1` / exit 0 | Missing direct `NextPacketSlot` import; B05-2 checked with direct index imports. `dgamma-raw/l2r95/B05-1/L2R95BackwardNativeAbsence/receipt.json` `ca017669b4edfb0e968d05b276a0d855623a3c8a4813c8195a35229dba65fa8e` |
| `B06-1` / exit 1 | Missing direct `Metatheory` import for `lookupReplacedFiber`; B06-2 checked. `dgamma-raw/l2r95/B06-1/L2R95FinishOwnerPresent/receipt.json` `db718e4a9114bb2bf30eda26ea71d7072a6f0d15ec9ddbaccba3ee9a674bb6b0` |
| `B08-1` / exit 1 | The nested form would not refine `transitionAction` of an opaque edge. `dgamma-raw/l2r95/B08-1/L2R95OwnerSurvivesChildTail/receipt.json` `72e15709d4f028e8a46f2e7439c95b3342d4df6575ad6e9a050efb1e9958d3f4` |
| `B08-2` / exit 1 | The dependent equality did not refine under a nested impossible case; B08-3 checked via an explicitly indexed form consumer. `dgamma-raw/l2r95/B08-2/L2R95OwnerSurvivesChildTail/receipt.json` `de68756d03b571ac856070ef9791aef94925dccbbfe143656c5142942ab99e49` |
| `B09-1` / exit 1 | The Begin frame already determines the Finish input; B09-2 passed it as `frameForward beginFrame`. `dgamma-raw/l2r95/B09-1/L2R95OwnerAtPacketEnd/receipt.json` `e7b4d61e64f48b28fb8a0fbd19ad145d7078e2f35218c62ffef057e2ff7cdc6a` |
| `B10-1` / exit 1 | Missing direct `Coeffects` import for lookup conversion; B10-2 checked. `dgamma-raw/l2r95/B10-1/L2R95NativeRootApartFromOwner/receipt.json` `66f4d1234dee0b0ab8d3aec03fa628ec44abf094dd1d2271ca1998be5573bc66` |

## Exact evidence pins

- `dgamma-raw/l2r95/START.md` — `e13184a3177f333a50b6573768454a17138b630485d27fda76c52da79230022d`
- `dgamma-raw/l2r95/PRIOR-ACCEPT-READBACK.md` — `7db70058d1a035758b60c84813dbdaf12457b81dbd9d552a7dd1784503e41e93`
- `dgamma-raw/l2r95/O6-L2R95-AUDIT.md` — `9d80d88f2a5127ea366330216c5b7e4ae17c1f700b94071d651a954b2cb4db23`
- `dgamma-raw/l2r95/source-head.raw` — `336f259292a015fb9172204de467464d0650553f896c1897fa3925273b934755`
- `dgamma-raw/l2r95/source-status.raw` — `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`
- `dgamma-raw/l2r95/source-ls-files.raw` — `60be95b21131ccf40ebe576b914db3cda6095d716ab9ab877c0753f11bf3369f`
- `dgamma-raw/l2r95/source-commits.raw` — `fdca7b953e8a09d8c1127f1344ee1fccbc50fd18d9a165ae0fe283dfce728082`
- `dgamma-raw/l2r95/source-numstat.raw` — `67dd758a93f8d2d5aa6fa5dfdaf63ec3289627ce7a27f16a37087a5521ba8ae0`
- `dgamma-raw/l2r95/source-blob-index.tsv` — `b550fe9fd620e068191e6dedc98c62e659eb20212864c1ff2ab0e68ae54b3792`
- `dgamma-raw/l2r95/proof-index.json` — `dbfb7920644a164de4e96bafd786c1c9496fa253195867fdd5ce4eb9326ced0f`
- `dgamma-raw/l2r95/proof-pins.after-D.log` — `9441ca78d32f51cc59ee132ce5f0bdd4ee2ac7ccc89a62afc6a1e1abf3fdd0ab`
- `dgamma-raw/l2r95/validation.plan.txt` — `18791c7bf54f833bda236e9d8927f05feba793263188a7467878749abe7534f4`
- `dgamma-raw/l2r95/validation-groups.json` — `beaa782950d1a56e41e50f58e907ff7908630f858978b939943461becd5f83d6`
- `dgamma-raw/l2r95/validation-index.json` — `9cd26a51ef72da11bef8da88b549c86f32e7a65f9f7f540e7acb283ce0f66f06`
- `dgamma-raw/l2r95/final-source-gate.log` — `ae05cd229ed7141a99615bda82a7342671bf77ffbcdd0700353a0b4ddea8731a`
- `dgamma-raw/l2r95/post-validation-gate.log` — `670485112d0a312865c2b3cbe39e4dc3b56b92b84ff8974eda61bbff8f7d87f4`
- `dgamma-raw/l2r95/incremental.verify.log` — `49c4c44a5b698d396346440b39532899cc6291fe9349dc41a38df55942f6f5b8`
- `dgamma-raw/l2r95/d-light/result.json` — `35dffbfb2901c9ae5bfe5c4efec45fde623b39f8cc97a74830b1b4b056de40b2`
- `dgamma-raw/l2r95/d-light.monitor.log` — `58c001da4295375bdd8c10dd8c0e46ece6f38cb9627214a487283d615157f14a`
- `dgamma-raw/l2r95/d-heavy/result.json` — `e24211b4eb78bb863bb2d6d7e62d91ed064b283600196074ba333025a4539148`
- `dgamma-raw/l2r95/d-heavy.monitor.log` — `2a7a997cf99efa83860044f9a4b8ec271f8c5ff59d26ca199bee55c1285abd5c`
- `dgamma-raw/l2r95/d-package/result.json` — `86afabb77546e464ae558fa3bcb26f3aac418898ff39fdf3d7fab7698ab1f903`
- `dgamma-raw/l2r95/d-package.monitor.log` — `60c9e3c4d59390ec05fcca2006de8724243c91870a182da92da9999eb9a99f0e`

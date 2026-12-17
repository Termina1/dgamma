# L2R94 — receipt index

Work-relative paths. `proof-index.json` indexes exact candidates, source/TTC pins, receipt/log/RSS digests, and guarded bind dispositions. `source-blob-index.tsv` couples the 18 source blobs to matching proof and D receipts; `validation-index.json` includes all 207 package seed pairs.

| Batch | Natives | Jobs cap | Guard GiB | Own Building | Peak RSS (B) | Recorded monitor `livePeakSum` (B) | First start UTC | Last end UTC |
|---|---:|---:|---:|---:|---:|---:|---|---|
| `proof` | 26 | 1 | 18 / 48 | 26 | 308,281,344 | 308,281,344 | `2026-12-16T00:48:32.087008+00:00` | `2026-12-16T01:01:52.199473+00:00` |
| `d-light` | 1 | 1 | 18 | 1 | 242,466,816 | 242,466,816 | `2026-12-16T01:02:31.200614+00:00` | `2026-12-16T01:02:31.590856+00:00` |
| `d-heavy` | 17 | 1 | 48 | 17 | 312,590,336 | 312,590,336 | `2026-12-16T01:02:31.940331+00:00` | `2026-12-16T01:02:40.888538+00:00` |
| `d-package` | 1 | 1 | 18 | 0 | 252,329,984 | 252,329,984 | `2026-12-16T01:02:41.230282+00:00` | `2026-12-16T01:02:57.217937+00:00` |

Native caps: 60 s light; 150 s declared-heavy; separate seeded package 120 s. All batches were serial. “Recorded monitor `livePeakSum`” is the maximum of the stored per-receipt field, **not** an independently measured concurrent maximum; this wording pays the L2R93 review P2. In L2R93 `d-light-1` overlapped without concurrent `ps` samples and used terminal `wait4` readings. No credit adjustment. Both L2R94 package streams were empty. No dependency rebuild or cache refresh.

## Proof rejects (all retained; not refutations)

| Attempt | Disposition |
|---|---|
| `A04-1` / exit 0 | Missing direct PacketEdgeFailure import plus noncoverage. `dgamma-raw/l2r94/A04-1/L2R94ReadSlotScanSpine/receipt.json` `6c7ee4f3847a2270378fdb7960b6d8573be78e72662ee6ac42dac081058090dc` |
| `A04-2` / exit 1 | Import repaired; noncoverage. `dgamma-raw/l2r94/A04-2/L2R94ReadSlotScanSpine/receipt.json` `3c926bdb45c078dc39b4d38c9eda87382296f0b09c9acf566e924dc7e923b014` |
| `A04-3` / exit 1 | Explicit tape/trail lockstep; noncoverage. A04 exhausted, candidate reverted. `dgamma-raw/l2r94/A04-3/L2R94ReadSlotScanSpine/receipt.json` `b7021a5aa4cb872ddbf1b911be78a84cbee10070f61bc850b0ef8b31d190e311` |
| `A06-1` / exit 1 | Direct specialized head matching reported noncoverage; A06-2 checked via authorized generic one-head readback. `dgamma-raw/l2r94/A06-1/L2R94ReadSlotScanHead/receipt.json` `eb5fb911826e33e586bf57f2fc6e4319ecf7e6739e356c5dd179c82c42401d95` |
| `A09-1` / exit 0 | Missing direct PacketSlot import; A09-2 checked. `dgamma-raw/l2r94/A09-1/L2R94ReadSlotScanEnd/receipt.json` `e59e79b34b0f6cb6e4637fcf8ea597e2e4ceb26c1cb2f130f1ae522a27002a43` |
| `B01-1` / exit 1 | Nested top-level Fired/shape pattern reported noncoverage; B01-2 staged evidence elimination checked. `dgamma-raw/l2r94/B01-1/L2R94ScanChildBirthFrame/receipt.json` `1aed3513a31434ca2801b1b96f995357c6190030d1965971355505081128439c` |
| `B02-1` / exit 1 | Missing defining Metatheory import for impossible foreign-owner equality; B02-2 checked. `dgamma-raw/l2r94/B02-1/L2R94ScanOwnerBeginFrame/receipt.json` `047c2526d042ea6ce3934efa1d31909d8c2d9aece9095bb51eadbeef97ba32f7` |
| `C01-1` / exit 1 | Nested head case reported noncoverage; C01-2 checked with a named locally quantified consumer. `dgamma-raw/l2r94/C01-1/L2R94ReadSlotWithTail/receipt.json` `d139b926a8d5970ee4be2dcf6a990035d57f8eac299537f954abe7e5a50b475a` |

The final incremental verifier passed. A separate mistyped supplemental proof-pin invocation supplied text bind logs instead of receipt folders and rejected before any native; the correctly targeted 18 proof folders all reverified after D.

## Exact evidence pins

- `dgamma-raw/l2r94/START.md` — `585dad8312006afe3d6715075425ac14af9be0288fb36dd3f90d9b451be4b672`
- `dgamma-raw/l2r94/PRIOR-REVIEW-P2.md` — `61826abb4fb7be746c7c9bae0769b3966814aec449b196e2ab0e26808a49c6f3`
- `dgamma-raw/l2r94/A-HEAD-AUTHORITY.md` — `33c7f9fda9ddd67ca110e9edc7c1a0c80f06d493d78884c2ad848c6540681766`
- `dgamma-raw/l2r94/EXHAUSTION.md` — `6e7aed0fe98047423e7ca2448d481da63c65949c4a3e5145aa97b11e6d1ffa9e`
- `dgamma-raw/l2r94/O6-L2R94-AUDIT.md` — `405236854c33e232c09e1472114cd1efd9fa9a95553aaedc42c8c31dc9f4c80d`
- `dgamma-raw/l2r94/source-head.raw` — `7b9277d82a5503fc936c692ecdefd587b71a0ff57d69437b18426a616160d340`
- `dgamma-raw/l2r94/source-status.raw` — `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`
- `dgamma-raw/l2r94/source-ls-files.raw` — `37fd5a9271be2dd2032ef9c30dc9d640760722ea989de04367730f8db64019b8`
- `dgamma-raw/l2r94/source-commits.raw` — `da30b0a65336daf6bcb7133a476c2ec8f4b4879add71cc3511250d4716144dd4`
- `dgamma-raw/l2r94/source-numstat.raw` — `ad961a822b048bd859ea6c6f35b5dc02b4c31c3424f138147f78eb029f757a95`
- `dgamma-raw/l2r94/source-blob-index.tsv` — `5211409e77a84891137f321d530a29e2ce7a87602e9012faf9f90286130e9883`
- `dgamma-raw/l2r94/proof-index.json` — `3a69b131b80ef34839e4fff93c8e50ebeb61f647028f6f8c4c80058a65b21ec6`
- `dgamma-raw/l2r94/proof-pins.after-D.log` — `b60186c2fb3dfeacb14a8dce7de00d269a5d5b872ace79d8c7db8f307e607fcf`
- `dgamma-raw/l2r94/validation.plan.txt` — `a8088adb2afef760aa31f91cf044eef312643ce27335af75418f694957b6c89b`
- `dgamma-raw/l2r94/validation-groups.json` — `fdb68581406778898b3b1923da8b9a1b49b68ef25a43c69f8902537a91007e4d`
- `dgamma-raw/l2r94/validation-index.json` — `4040bebabf9079ab57676e1c8e2ba86ab03f00bbf1cbf92bcdfc6e3bbec75781`
- `dgamma-raw/l2r94/final-source-gate.log` — `a843321793ae8a9b4b5b913c6313d1350ff8b3c4253c356dbc2538f1987702bb`
- `dgamma-raw/l2r94/post-validation-gate.log` — `6d3aea741c120cb3bf3750466da21815d6e4c5791679be443c4317aedeafc055`
- `dgamma-raw/l2r94/incremental.verify.log` — `57f4c000faca06e628aa917d491c5b110857a543ed4b4fb784ea5c950fec6d50`
- `dgamma-raw/l2r94/d-light/result.json` — `12acee918e0d2e20413f7768b2066d2c2274aa6d8baf5f916a390cf2a283586b`
- `dgamma-raw/l2r94/d-light.monitor.log` — `8217514629a81ef857dae296463fb3950b115cf9bfef98daedd4745ebb8130ef`
- `dgamma-raw/l2r94/d-heavy/result.json` — `4c537c8aae1c3cdab40dd8348ef3a9cf82ddb6c0c68a6d0a4aa4d42d0d50cebc`
- `dgamma-raw/l2r94/d-heavy.monitor.log` — `b20c879fc37159d316752c14d894d7509ece23ff2c26350d5d256a2625685904`
- `dgamma-raw/l2r94/d-package/result.json` — `2d1535bd07bfabfee8151b3ce4a6f35fa6515740afbbec118e4b1a28d526b4eb`
- `dgamma-raw/l2r94/d-package.monitor.log` — `9201caf1c3e7fac0cf9720ec3eac8719f893989fe77af3972a99160172d55731`

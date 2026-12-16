# L2R101 — native receipt index

Work-relative paths. `proof-index.json` indexes exact candidates, raw streams (including the interrupted A02-3), receipts, binds and supersessions. `source-blob-index.tsv` couples the 43 final source blobs to their current proof/validation receipts. `validation-index.json` contains D pins and all 207 package seed pairs.

| Batch | Starts | Jobs cap | Guard GiB | Own Building lines | Peak RSS (B) | Recorded monitor livePeakSum (B) | First UTC start | Last UTC terminal receipt |
|---|---:|---:|---|---:|---:|---:|---|---|
| `proof` | 60 | 1 | 18 / 48 | 59 | 1,858,600,960 | 1,858,600,960 | `2026-12-16T03:49:31.908313+00:00` | `2026-12-16T04:25:13.360834+00:00` |
| `d-light` | 37 | 1 | 18 | 37 | 1,593,049,088 | 1,593,049,088 | `2026-12-16T04:25:59.851557+00:00` | `2026-12-16T04:26:25.523243+00:00` |
| `d-heavy` | 6 | 1 | 48 | 6 | 1,592,967,168 | 1,592,967,168 | `2026-12-16T04:26:34.201877+00:00` | `2026-12-16T04:26:51.925117+00:00` |
| `d-package` | 1 | 1 | 18 | 0 | 252,329,984 | 252,329,984 | `2026-12-16T04:26:59.642355+00:00` | `2026-12-16T04:27:15.769453+00:00` |

All batches serial. Caps: 60 s light; 150 s declared-heavy; 120 s seeded package. The proof Building count includes the one raw A02-3 line without a terminal receipt. Peaks in this table are recorded terminal-receipt values; A02-3 has only its partial RSS trace. All accepted non-package checks have one own Building, no Error, exit 0 and a fresh TTC.

## Nonpasses and supersessions (not refutations)

- `A02-1`: exit 1, nested pattern fought an erased tail index. `dgamma-raw/l2r101/A02-1/L2R101OriginalControlRequests/receipt.json` — `ed346d0635415378c63f930ec2fdf6e06383787e1371978714c13f7d32fa2b05`.
- `A02-2`: exit 1, two separate case motives would not convert. `dgamma-raw/l2r101/A02-2/L2R101OriginalControlRequests/receipt.json` — `ffd34fcaf47398e09e892297c27d22c7f305f72fd88b7196218217d4bcbb1df4`.
- `A02-3`: native coverage Error, outer tool timeout before terminal receipt; raw stdout pin (see A02 record). `dgamma-raw/l2r101/A02-3/L2R101OriginalControlRequests/stdout.raw` — `341fa19f31fea76d138ee2d2b3cfa3773bebda49aeb447663b249f2adb313413`.
- `A05-1`: exit 1, specialized cursor/spine not covering. `dgamma-raw/l2r101/A05-1/L2R101SpineControlRequests/receipt.json` — `056fa7928fab6c24afa2a25649d6dc26ec494ea0f7ba7f5de77a4d6736fd55aa`.
- `A05-2`: exit 1, explicit cursor plus spine still not covering. `dgamma-raw/l2r101/A05-2/L2R101SpineControlRequests/receipt.json` — `749411ad0b52d258a7652e6ef1df914955a05c392dd3cc0a8ef039d442b68d88`.
- `A05-3`: exit 1, local `nextIsNotBirth` non-covering after generic spine clauses elaborated. `dgamma-raw/l2r101/A05-3/L2R101SpineControlRequests/receipt.json` — `e7488bff9d7ea1c8028b808f86da66a2ebaffc12f9278febab6417365bddb8aa`.
- `B05-1`: exit 1, direct Metatheory import missing. `dgamma-raw/l2r101/B05-1/L2R101ReadChildCore/receipt.json` — `65a0a5dcae41f942990c7c35e51f8040ac038ac2c38c6c8f74fd1817296e624e`.
- `B05-2`: exit -9, timeout. `dgamma-raw/l2r101/B05-2/L2R101ReadChildCore/receipt.json` — `63c68beae703dff399f2caf4423ee0c98187c346da5ff79acf5018a2a9174651`.
- `B05-3`: exit 1, unsolved Fired source index in explicit assembler type. `dgamma-raw/l2r101/B05-3/L2R101ReadChildCore/receipt.json` — `54d8a0925936036ca18cae5056792e8fc28a82a056eac0d6d36fbea4b70d0080`.
- `B14-1`: exit 1, non-decreasing Bool call rejected by totality. `dgamma-raw/l2r101/B14-1/L2R101PlanAtCut/receipt.json` — `3a945375ec4ae976540ecf58c10651b1950ca0bed866dd8bd9dfe03f6bfbde55`.
- `B17-1`: exit 1, direct forced-scan import missing. `dgamma-raw/l2r101/B17-1/L2R101QuietFromObservedCuts/receipt.json` — `d720c757f56faa84ce2df1c529ca8a7a198f98ad75163026f89a43896e63e709`.
- `B18-1`: exit 1, missing direct Child lookup definitions. `dgamma-raw/l2r101/B18-1/L2R101ObserveOriginalCuts/receipt.json` — `93d0e6a7205dce2b893382d15f738aae26e9b04bd9c454d4f25ea6f5803ef5c9`.
- `B20-1`: exit 1, direct cut observation type missing. `dgamma-raw/l2r101/B20-1/L2R101LiteralQuietExtensions/receipt.json` — `06684a0f7c5382d89588c7c72c19b20f3dbe7b6ec704f5205e0fe516e932d3a1`.
- `B20-2`: exit 1, direct release-quiet type missing. `dgamma-raw/l2r101/B20-2/L2R101LiteralQuietExtensions/receipt.json` — `9ba025b3d7550a2cac7b972922421155f325fe521d56c658b8c151afd0de85f3`.
- `B21-1`: exit 0 with Error, missing direct packet state projection. `dgamma-raw/l2r101/B21-1/L2R101LiteralReleaseScans/receipt.json` — `acea196b381c27bf35ab7927e59b23240d6afeffe6926f873b8fd6e8d0933d34`.
- `B21-2`: former proof PASS, same-API replacement authorized during closure repair; not current credit. `dgamma-raw/l2r101/B21-2/L2R101LiteralReleaseScans/receipt.json` — `68b500d4e32362dc73d4334e4310172c6516ebab667afa269397fa1fd6dbe92f`.
- `C09-1`: former proof PASS, same-API replacement authorized during closure repair; not current credit. `dgamma-raw/l2r101/C09-1/L2R101RelocatedPhaseScan/receipt.json` — `f27937dcc977f5fba20594fa8719fba9dd3e3cd2bbff7216369c183e80386b77`.

## Evidence pins

- `dgamma-raw/l2r101/START.md` — `02982fd673defbd73bac8036931f5bcb7f73b4c743e4bdde34bd361c06b2bee7`
- `dgamma-raw/l2r101/A02-EXHAUSTED.md` — `e700d1281afa1062339563b0911be8a4dcc7d4808317d6a277cce6bb15583d78`
- `dgamma-raw/l2r101/A05-EXHAUSTED.md` — `eb4c7f2c8143d43d17b593e0500561b7c3d6378bd4d2d8e94e456d15dfc91a78`
- `dgamma-raw/l2r101/B05-EXHAUSTED.md` — `9192c59a0eb5484bb043c1b754eeb36f0fb8a31f2a5219bd131b07748d74e866`
- `dgamma-raw/l2r101/CLOSURE-REPAIR.md` — `cd20ababbbc6dca068dd29a2aa26900b358fac14d725d4d48b2edc4810ffa48b`
- `dgamma-raw/l2r101/rejected-source-closure.txt` — `37ef5ca4a88957066a3373d743c966513d7809c8ad098024fc3613fae379e1d3`
- `dgamma-raw/l2r101/source-closure-review.txt` — `1501737623366f049c09845d5fb9c26191c4ec37aa85e619885fe3a0d79e1c65`
- `dgamma-raw/l2r101/proof-index.json` — `2728778fac530c53046bb90e029623bf40af5821353db4a77983795ec8749eb5`
- `dgamma-raw/l2r101/source-blob-index.tsv` — `ea7c64faee3f43e61e87807ac16cbefd9bcf45f7d267cff35a87e049439aacea`
- `dgamma-raw/l2r101/validation-final.plan.txt` — `bce6cf9d2c0ed39138e905fa7b51ef8bddbe512208f95207904da3b9f17e50b6`
- `dgamma-raw/l2r101/validation-groups.json` — `ebb9bd04aa9e3278f813f0b25b96eaddf38fea2392e6c1663043f3ef73f9496f`
- `dgamma-raw/l2r101/validation-index.json` — `d6142bd1fc22c0cf239852b8db76ed7173f8b0b72bb3c33f5036d7331054546b`
- `dgamma-raw/l2r101/repaired-source-gate.log` — `d7eeaba8d51e33f4062353e323f540c615d428d8a282d9f4be981b1c6c778650`
- `dgamma-raw/l2r101/post-validation-gate.log` — `1aaed6294f81aa28aa75241dc1b8922467266089eb35674a1a4ff01cae5357d6`
- `dgamma-raw/l2r101/incremental.verify.log` — `22eb5a0da1a7a807db910e1bfbaa1b1f9e9a1436938f01f7d85a63f3fa79293b`
- `dgamma-raw/l2r101/proof-pins.after-D.log` — `dda0b782ad14a70985fed9aa9aa2d60eade2cb80f82bf52ee65f7d85b2b6ff20`
- `dgamma-raw/l2r101/review.diff` — `f91e94f43b91366e1795c523c85a9149925380c3be29f2d2c38ad2fae0952282`
- `dgamma-raw/l2r101/d-light/result.json` — `527e98c0d046757f153555c12813443bf4606f83f701037adf59e4bdd9f9ff84`
- `dgamma-raw/l2r101/d-light.monitor.log` — `982dcd194c0879026ee3a5f5de72a290f2887dfe1b6dd4d272c1fdc8b72cefe8`
- `dgamma-raw/l2r101/d-heavy/result.json` — `861ce22327074955062a066bcadc4d1b9ffafaeb3d76e55499036c09631aaae3`
- `dgamma-raw/l2r101/d-heavy.monitor.log` — `80fcfe3232aa514be42b919d3c4385ca8d546b4cc2e9ea502985a93960043143`
- `dgamma-raw/l2r101/d-package/result.json` — `c1b186de93fedbee67d7532c6af638148b32279ae04bb402e1c01bc5fccdfe29`
- `dgamma-raw/l2r101/d-package.monitor.log` — `d2671ed8122048a45f908da6527ef1d8a7962e8e5b175c4cdca757cb1e7446a4`
- `dgamma-raw/l2r101/O6-L2R101-AUDIT.md` — `bad7292d54b90e8eba14fa3ff587a2fc5ebe6882ba6280ef9c3d26b2dca6394c`

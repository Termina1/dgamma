# R285 receipt index

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/r285/`; paths below are relative to that root. Source base `67e4a460bfc86b645bee4aa8e1390e70993232b7`; source HEAD `8550c2cb1c15242ad4814184bdad4048e5f93693` / tree `153c3aa3035cd5d94ffea6d0b5474867a6d98f21`.

## Guarded proof binds (20) and incremental validation (20/20)

All qualified target natives exited 0 with sole own `Building`, no Error and a fresh target TTC. Proof and D ran serially at guard/48. All 20 bound/D source and TTC SHA pairs match. No cache-refresh V, unintended dependency rebuild, target repeat in D, or FULL.
Max accounted process-tree RSS: 10,863,640,576 B (qualified proof), 11,765,055,488 B (D). Longest proof / D: 200.310921 s / 202.566138 s. Found 20 new targets and no preexisting transitive dependents (`FINAL-PLAN.txt`, `FINAL-GROUPS.md`).
Qualified proof window `2026-12-16T05:45:45.435583+00:00` through `2026-12-16T06:05:48.278554+00:00`; D `2026-12-16T06:06:42.503383+00:00` through `2026-12-16T06:11:16.899368+00:00`.

| Unit | Bind | Proof receipt and SHA-256 | D receipt SHA-256 (`FINAL-D/<module>/receipt.json`) |
|---|---|---|---|
| `A01-1` | `34e2d98628` | `A01-1/R285ReplayPhysicalOA/receipt.json` `6723d7e5890b1cc6f705b55dad54b9992e2d0450c0bf5150db8861776aff23f9` | `eae93434c5c36eb300eef7e60eb6d09b84d0268307cda668b825aec6d8e340d7` |
| `A02-1` | `593a541253` | `A02-1/R285OriginalRoleHit/receipt.json` `f6e32e93ed1d1971822bd768dad5443c9ce7ac43f2af22a1a03478ddc4c5a562` | `626b06033bb29c8a325916c95168a5ec94153209fa9759a031c3cefef57daef1` |
| `A03-1` | `142597b085` | `A03-1/R285StoredOrdinal/receipt.json` `f73b88dd4b58d74c5d864c5e9dea2a4fe386094a3a30c60cafc7019963c0cbaa` | `3e62efbd3d05ce481d483861e1037ee7a5e83810e813e55ca18c3b0473e0599c` |
| `A04-1` | `7d407116dc` | `A04-1/R285PendingLeft/receipt.json` `8f3bef3732d5b032e8b4a98019b4027fab85f045e26116105df6f82386374cf5` | `0005db8a4b20c95ca4a0df82a23c320159127ba4a7d6cda6dc630328201e6ba2` |
| `A05-1` | `ba61af8588` | `A05-1/R285CheckLeftSource/receipt.json` `932fe20d5a50f6ef47d38d90f12b8fb25db3a43f41cc92b04223a49f4539a5c4` | `44aa1207781db809625e4adeedbab1a4784622496445be6bafc9d815ed7bfccd` |
| `A06-1` | `a98cd20f60` | `A06-1/R285PhysicalAttempt/receipt.json` `3c7f3dc6c481da9d5c904bcbb305921dc3e97c8f6c546860605959e6e38d0ca9` | `08fcd5ed2fe107cfb8b66dab9f0f9e63faa2125c5e88393e8ee13ad3110e0add` |
| `A07-1` | `4f4d0bba51` | `A07-1/R285TryPhysical/receipt.json` `1f2002c502684b5e82d0c46f504e6c19a3cb4f7697b1d228929ca6ed1ea562fc` | `ec2449a398bac13ca42eba158c566b4f2b095350cc57ce110b12163e9b612ad2` |
| `B01-2` | `84c6b855c1` | `B01-2/R285MovePending/receipt.json` `c790be7e5c63fee49b134e9df5fdfb39e0acc6f224e2feb1920eaa93c912929f` | `0419c4872ac236539b37bc05ddf4454312d30b19500ce4bad9737938cf4974b3` |
| `B02-3` | `1294bd42ed` | `B02-3/R285ContinueFromHop/receipt.json` `8e8fc43feaf321e3903fac496bf6050004c4e1ba811f815a137c92f247fbb103` | `c401120b497a5ab8a7d84b2982d83e33773399db860e8dded7c3beb0776de26a` |
| `C01-1` | `b24a876250` | `C01-1/R285DidSeal/receipt.json` `f1cc8d67d94dc2ac176661a387d38945ba03bba1e63bb4f4a06614b65d5b63bc` | `2d7ebf6556cf27ed05b6338ed3f5b0a8422f4623b88a17ce56622b6307f0b425` |
| `C02-1` | `a742179e29` | `C02-1/R285Sweep/receipt.json` `9d45e92dd1bf12991988bb921ffeda0f60a6f8f61d9c84f6fa77ced8ea1470f8` | `6a24302ad2ab13d0593e6a10f10c8342b99ab84f0fa13a96314449fe581a3795` |
| `C03-1` | `f059d2f80d` | `C03-1/R285RunSweep/receipt.json` `48ecc5351c06efb65fca0ba754c468a5f66cde85208098bcbc9265ff1b6745c6` | `0aa3a66514ee91929e888bab2e6c48139405c721024544a782cc11bf8731ebdc` |
| `C04-1` | `625df40800` | `C04-1/R285SweepAfterHop/receipt.json` `f626729d9a75c434f469267eab442fdca424b2e1a37bc6d7466f48bcc10f0b13` | `1bb87c581596f59e9028cc7c52c3cae598b47f6945ffef2c2b194c16be38b06d` |
| `C05-1` | `b934acc24f` | `C05-1/R285SweepLast/receipt.json` `09a1c1e75b7234b46d1a084f67d9193621a661108e001ae76bbb14beea6ed68c` | `d17258c5f864c316ef1249dfc5f60b62eee4cbd5f81701be48e428f41ff4735a` |
| `C06-1` | `d8017c62b4` | `C06-1/R285SweepSites/receipt.json` `31701e778a823196238746fa1f79be01d3b3630e4a8e807833c1de99cf56651f` | `25ed6e0642c5bddc5be3e0da699d4b32de79a98077fbe53f2b8b269f20da1d0f` |
| `C07-1` | `56f7cb3c6a` | `C07-1/R285SweepStoredPrefix/receipt.json` `9d7f6f7c0dac4a93ce1742db8f0369ab6dc5d6fe3c81f6ab561acbfcf5a13bce` | `eeca87e17784058285c5cb0be50175f5f2c85e96c1e43232b49e67dd5541db32` |
| `C08-1` | `f040a261c3` | `C08-1/R285ReadPendingOrigin/receipt.json` `7329ca5f7e25a336c898c114192ae8ab44afb08ee66c61a5a51a4b944c8e992f` | `df20cfca76b5ea1578632bbe9372f04a494195dfcb24ad72a6bbf9ea7378d4e2` |
| `C09-1` | `c8f982f2f3` | `C09-1/R285SweepRightFollows/receipt.json` `ab7449d3a44673d1553d8443d9d7edaefeaf62f231a2de573a97b5d99bd5eaca` | `c018a57d3579e6f7de3f49ebfa0c0185e4f4ec4a361f71e28ddddcdaf58d7aa8` |
| `C10-2` | `11f479770b` | `C10-2/R285SweepResidue/receipt.json` `10f93c17aa015295d1f4edbcabec4089e2a2770dd372b3412282d17c34b6436f` | `48e53b0dfa0df6b3fdaa6eabc747c1677656de55629fb20499e91dce128745b9` |
| `C11-1` | `8550c2cb1c` | `C11-1/R285SweepLeftDisplacement/receipt.json` `13b735f65fada2493d85fc32cf82d6479434d1388549e7032658082bb4ace95f` | `8f7bfec760b615865d79c36a13ee14033f33e12c3a8dad22e73d2afcf10cde6a` |

## Rejected proof natives (4; no credit)

| Receipt | SHA-256 | Disposition |
|---|---|---|
| `B01-1/R285MovePending/receipt.json` | `4aad7858e3ba962dcff97b96811b8da37eea1445e97c465b4b883c504f2161a6` | Missing direct defining import DGamma.R282HopHistory; exit 0 with target Error. |
| `B02-1/R285ContinueFromHop/receipt.json` | `cfe4438ff2b65b0cfe65e1616dca5ee96b6a87f166bb668122d38fb13c8421df` | Missing direct defining import DGamma.R282HopHistory; exit 0 with target Error. |
| `B02-2/R285ContinueFromHop/receipt.json` | `fc8e3a243bdff4c03819fc4212f4abc3d42b9f9192094dc5231b5b49c9c19ca1` | Missing direct defining import DGamma.R281ReachedOARefusal in dependent result conversion. |
| `C10-1/R285SweepResidue/receipt.json` | `2a6da9e22f54b8500592bd2cd9c5b71ef96b64885627722dd7295a56f194131e` | Syntax: a dependent pair in a product field needed explicit grouping. |

## Seeded package and gate

- Separate seeded package (`--package`, guard/18): exit 0, zero `Building`, empty stdout/stderr, 207 unchanged seed source/TTC pins, 17.036160 s and peak 1,031,012,352 B. `FINAL-PKG/dgamma/receipt.json` `fba6ee9ec98ea360db1bd4dc9e48c9a25a3a2b4ac819a8a3c7ac84c118a64b4f`.
- `verify.py --since 67e4a460bfc86b645bee4aa8e1390e70993232b7 FINAL-PKG FINAL-D`: `INCREMENTAL OK 20 + package/207`.
- `gate.py main BASE --others-live`: source path scope and index agreement; Git clean except the three historical untracked entries; production freeze, six protected hashes, three spans, four verbatim declarations and census `[1,2,0,0,0,1,0]`. No compiler candidates at sample. Source-range `git diff --check` passed. House spot is separate.

```text
0340741738a8ad591be44f858d72b12818cfe6727757cec7011efc728c7db9bf  PRIOR.md
12d698eb36be22581d9974d717d8dc886b3903b85bc562e98baaf4b20e20cae1  PRIOR-REVIEW.md
321f5d86ff24b46eaf801164d4ac28eedc99d8963f81aede3a102ae445304d5e  DECLARATION-AUDIT.md
a3c51917439286334429d5edeb7112f6ec25ee6f01a80a488232283d1522db75  DELETION-IMPORT-PATHS.txt
db253518df933ed715f9273d1a18bee4cd898e0f98e341ccd69bafd613fcff46  DELETION-LEXICAL-READ.txt
275bddbc55729bfebff62761f956803eb3d51732f981cf9ac7c5c0498998f99a  DELETION-LEXICAL-FINAL.txt
d0b12679a2f771cef183dd0deda16688f8e6792d90f5a73fad6987246aa8a1c0  PROOF-INVENTORY.json
c4410391e378cb42d2a9488ad813064e190dc1a22057e454036dba94efe85f52  REVIEW-SOURCE.diff
2c979f43a7f9118d44dde479842ca031fa04c4eb51337c7404ab972fba37916c  SOURCE-HEAD.txt
cf4b3fdeb461d7ea07debccf4d3b82579e43a7f1a7fb6da974b8d013f22d8a06  FINAL-PLAN.txt
eb7ef9ceb3fde7a9392a036e2cdbfdb4746ce902926f1fc9d0a542a61aefbfc5  FINAL-GROUPS.md
9381af86ca1c065bed675dc864e1f14f57e44d75c41e440bbf33a2d26f752418  FINAL-D/result.json
db97774ed284ead06221de0ffcd8f207d45268db082281a839dbb23d85445b67  FINAL-PKG/result.json
76e9c2c6977daf353dd405122256322da508394def3b747dd5cd9168b6499fc0  FINAL-VERIFY.log
eabcec23ee48594b3fed491c4a4149d79e7b850bbb46093166fc26197baa2549  FINAL-GIT-GATE.log
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  FINAL-DIFF-CHECK.log
```

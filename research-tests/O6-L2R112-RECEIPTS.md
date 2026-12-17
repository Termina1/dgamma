# L2R112 — native receipt index

Work-relative paths. `proof-index.json` indexes all starts and guarded binds; `validation-index.json` records D and the 207 package seed pairs; `validation-groups.json` is the prechecked grouping.

| Batch | Starts | Guard GiB | Building | Peak RSS (B) | Monitor `livePeakSum` (B) | First UTC native start | Last UTC native terminal |
|---|---:|---|---:|---:|---:|---|---|
| Proof | 42 | 18/48 | 42 | 1462190080 | 1462190080 | `2026-12-16T09:39:25.644741+00:00` | `2026-12-16T09:56:18.542399+00:00` |
| Incremental D | 32 | 18/48 | 32 | 1462190080 | 1462190080 | `2026-12-16T09:57:38.009033+00:00` | `2026-12-16T09:58:33.802255+00:00` |
| Seeded package | 1 | 18 | 0 | 252329984 | 252329984 | `2026-12-16T09:57:21.428207+00:00` | `2026-12-16T09:57:37.488099+00:00` |

Proof caps: 75–95 s. D: 90 s light, 120 s declared-heavy; package 120 s. Heavy D stayed serial; light groups had at most three pairwise transitively import-independent processes. Largest conservative sum of per-target D peaks in a light group: 793,034,752 B. Every accepted research native had one own Building, no Error, exit 0 and a fresh TTC; package had zero Building and 207 unchanged seeds.

## Ten nonpasses

- `A03-1`: Inline authoring escaped the name lambda as a newline; syntax rejected. `dgamma-raw/l2r112/A03-1/L2R112ScanChildWord/receipt.json` — `daeb6b341ce3b48858576de1ff05b1be47bac35bc2b6554f9ab3f70b5e7bf0e5`.
- `A05-1`: Missing direct `nativeRequests` import; exit 0 with Error rejected. `dgamma-raw/l2r112/A05-1/L2R112DiscoverRawChild/receipt.json` — `858db022ad9413850bc89957e57a48d7e5a5971912b621b3b41c49514ffeccf7`.
- `A09-1`: Neutral certificate projection did not identify the concrete returned destination; the next attempt matches the success constructor. `dgamma-raw/l2r112/A09-1/L2R112ReachedChildAt/receipt.json` — `50ab8dd4091cb8e44dad1c03c4c7a796067247599643d12622cf81e75042d9c5`.
- `B03-1`: The natural-addition successor equality was used in the wrong direction. `dgamma-raw/l2r112/B03-1/L2R112AdvanceMeasure/receipt.json` — `93f3989804f0a95d20d6b3b6c4e59966a8fe958b7c3b282b5904c185165ec8d9`.
- `B04-1`: Missing direct `PayloadWholeRefusal` import. `dgamma-raw/l2r112/B04-1/L2R112IteratePayload/receipt.json` — `ae3b7ed45e4bebf004ba64a3267d55933ab50747c812c4cee7b53a667ce65210`.
- `B04-2`: Missing direct `CertifiedPayloadWhole.certificate` import; exit 0 with Error rejected. `dgamma-raw/l2r112/B04-2/L2R112IteratePayload/receipt.json` — `9f13ded926e45cfd773bf7eded4b398245ca8091ae388707234757c422d6d239`.
- `C06-1`: Missing direct `CoeffectContext.bindings` import for snapshot conversion. `dgamma-raw/l2r112/C06-1/L2R112ObservePayloadRun/receipt.json` — `efecaf90f4f9551009813f633b7258e354ce47356f07e8918bf11abfed8a96f3`.
- `C06-2`: A local observer captured rigid run indices, preventing refinement in the absent branch. `dgamma-raw/l2r112/C06-2/L2R112ObservePayloadRun/receipt.json` — `b6e2b8099ab6e2dedfe900a5055274542e137aeeced958bcbcf9ec173acf33d7`.
- `C07-1`: Missing direct `requestPayload` import during the terminal-predicate conversion. `dgamma-raw/l2r112/C07-1/L2R112NormalizeVerifiedPayload/receipt.json` — `59c799e4e44eed07cf56a025a6542637b876ce0d1c231e04b1ad6d1f35288723`.
- `C09-1`: An explicitly bound target index did not refine to the concrete indexed successor. `dgamma-raw/l2r112/C09-1/L2R112LiteralPayloadDeterministic/receipt.json` — `cd3f87dc3c676de18ae9ddc76a543d99a0957dbc132d78f7505fa94abf454f84`.

## Evidence pins

- `dgamma-raw/l2r112/entry.md` — `97f09c0330b88ec2f8fcbb09f1a43add69bab77b9ee962eadef4d2b72f822cfe`
- `dgamma-raw/l2r112/input-closure.tsv` — `0890ddad1c5247a33df3e2540d8eb4a0104cad11ca39b03ccf88a62c1db1aca2`
- `dgamma-raw/l2r112/source-head.json` — `6b64551b1308dfdd1e79e4e72e3576af53c497b4f96c5036cc0585f8be6a03f3`
- `dgamma-raw/l2r112/source-closure.tsv` — `39ee6f2ea9b5d2aedaa8ebc98405a7737d4aef0ee6c5691b31a97f1eca520ef4`
- `dgamma-raw/l2r112/proof-index.json` — `0ec74aceecb6851819aefd81326836b4281faade31763039b18d0bc1d5e6c7db`
- `dgamma-raw/l2r112/validation.plan.txt` — `71a213302cc1bb2efe44919c0eff7fd5d562a6cabb2f8b6d727c47fd2ed2b55a`
- `dgamma-raw/l2r112/validation-groups.json` — `3cfc235ed5a1a41ca8eafc002646b96ad0f3ba9d4654b4902e753e17d85adc5e`
- `dgamma-raw/l2r112/validation-index.json` — `d9f5eb042c246e80ed560eb21cda9dd278d27cf9211c3b26dca4ba84b212d335`
- `dgamma-raw/l2r112/source-gate.log` — `bb1d0d113c6c19f6fd146146a5e958a42a635b1ab9831958f0f79b93f16e6147`
- `dgamma-raw/l2r112/post-validation-gate.log` — `cb3d5cad38838ce4801febe4e55dd8d3938adcfb2f4eafafeafc3654b7df0c9f`
- `dgamma-raw/l2r112/incremental.verify.log` — `716831688b7f61bf0951038f88215fb2b4dccd8f243e484c7a0d589662a13dc1`
- `dgamma-raw/l2r112/proof-pins.after-D.log` — `11d4b86a5b96b672c98301eb1787c987ed6173de46cceb5202e385a8ff746ee8`
- `dgamma-raw/l2r112/review.diff` — `7f9e87df81067267c9548a5d949a77a6baa69e93a65e3596b65c776c544e3a5a`
- `dgamma-raw/l2r112/d-package/dgamma/receipt.json` — `87889f19639070204813e51e717f5dd80da0a920047be2bd4b55136a93a7c18f`
- `dgamma-raw/l2r112/O6-L2R112-AUDIT.md` — `ca2fed6fe5c857fb22cf632d885767c6f3b5bfde93dbaa42597d7a9f34c3060e`

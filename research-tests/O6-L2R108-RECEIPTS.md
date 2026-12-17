# L2R108 — native receipt index

Work-relative paths. `proof-index.json` indexes every native and accepted bind; `validation-index.json` indexes D receipts and all 207 package seed pairs. `validation-groups.json` pins the prechecked import-independent grouping.

| Batch | Starts | Guard GiB | Building | Peak RSS (B) | Monitor `livePeakSum` (B) | First UTC native start | Last UTC terminal receipt |
|---|---:|---|---:|---:|---:|---|---|
| Proof | 89 | 18/48 | 87 | 1493696512 | 1493696512 | `2026-12-16T07:40:12.954692+00:00` | `2026-12-16T08:13:01.906414+00:00` |
| Incremental D | 73 | 18/48 | 73 | 1493647360 | 1609531392 | `2026-12-16T08:15:09.631779+00:00` | `2026-12-16T08:18:17.945979+00:00` |
| Seeded package | 1 | 18 | 0 | 252329984 | 252329984 | `2026-12-16T08:18:18.358838+00:00` | `2026-12-16T08:18:36.042835+00:00` |

Proofs serial; 60–150 s caps. D: 120 s light, 150 s heavy; package 120 s. Heavy D was serial; light D at most four pairwise transitively import-independent processes. Largest conservative sum of per-target D peaks in any batch: 2,286,239,744 B. Accepted research natives: sole own Building, no Error, exit 0 and fresh TTC. The two timed-out B18 attempts had zero Building; the third used a fresh-indexed consumer and passed. No compiler failure is a refutation. Main compiler overlap was observed at source gate and post-D, and `d17` records waiting for older heavy monitor; no cross-lane signalling or lock.

## Nonpasses

- `A04-1`: Erased empty-field selector used through unrestricted composition. `dgamma-raw/l2r108/A04-1/L2R108ReadEmptyPayload/receipt.json` — `28a53f4fce52d445f200500dfb6a3d2845bf74d9cb88fea85725e5ce6c9966a3`.
- `A04-2`: Reserved binder in the erased refusal lambda. `dgamma-raw/l2r108/A04-2/L2R108ReadEmptyPayload/receipt.json` — `c75beff87b505908602a332f5b57834d6dff34305a96210b2fc2fed5295f25e4`.
- `A08-1`: As-pattern kept the payload family stuck; use the actual birth constructor. `dgamma-raw/l2r108/A08-1/L2R108ReadChosenCell/receipt.json` — `30ac61ca3a0a0ceabe92f4bf9090d0653c429495681f919aef3672f63e3b5f98`.
- `A15-1`: Exit zero with missing direct `PacketSlot` import, rejected. `dgamma-raw/l2r108/A15-1/L2R108ReadCutCells/receipt.json` — `b9f810b49f16e53e82402d3aa347e951a370735e2a101b35a92d9ad1b920d431`.
- `A22-1`: Cannot destruct the erased `Subset` witness in a runtime pattern. `dgamma-raw/l2r108/A22-1/L2R108OriginalWord/receipt.json` — `b6df17ec062e43d9ee5c20ffa6f2916d7fdad15666dd5950d0971b8ac6a1c5b4`.
- `B01-1`: Missing chosen name binders in first signature draft. `dgamma-raw/l2r108/B01-1/L2R108ChildSourceGuards/receipt.json` — `0e20c541cba9bcd4b6b754f7df5deda23a098cba799b5ffbad2b0d15d0957d5e`.
- `B03-1`: Missing direct `Coeffects` reduction import. `dgamma-raw/l2r108/B03-1/L2R108ForeignLookupObserved/receipt.json` — `0126ebf04b9be7a0b584afbbf7386c71a9b46a057b8fb307273d490d74684370`.
- `B12-1`: Missing direct `Metatheory` import for the replacement read. `dgamma-raw/l2r108/B12-1/L2R108FinishObservations/receipt.json` — `8987b65318b45368082855f2f530365d5eb5ff1e2f3d01dc6dfe4fa6a917fecb`.
- `B12-2`: Finish plan consumer captured a rigid old owner index. `dgamma-raw/l2r108/B12-2/L2R108FinishObservations/receipt.json` — `fad2733b60643150c42adb5001b2d2223aece191faa7d374a101d15871cd7642`.
- `B17-1`: Unrestricted function composition did not align erased equality. `dgamma-raw/l2r108/B17-1/L2R108DerivePacketRows/receipt.json` — `6e05461652d3e61b3438ccb4d9d30476e2b5d1009d7d5d57d8a0abf0e6fca877`.
- `B17-2`: Missing direct `Metatheory` import for `actionOwner`. `dgamma-raw/l2r108/B17-2/L2R108DerivePacketRows/receipt.json` — `ef2fce1cb28caa53f220324082c36a011628b145937ceb007c20517ee22ac21a`.
- `B18-1`: 60 s timeout; two rigid dependent views in one pattern. `dgamma-raw/l2r108/B18-1/L2R108ScreenFromRows/receipt.json` — `f0c9b14437cef74225051a4a7a3c8c83c1f1e371e70ae8992b7769f7b13869df`.
- `B18-2`: 60 s timeout; explicit constructor indices alone did not remove the seam. `dgamma-raw/l2r108/B18-2/L2R108ScreenFromRows/receipt.json` — `460ab6f7338a776f12c2908fd99e6cfd53ed3afad06597e820b3d49807ae3985`.
- `C12-1`: Old local replace helper was specialized to `Nat`. `dgamma-raw/l2r108/C12-1/L2R108WriteUnderChosenFrame/receipt.json` — `43d9d64b20ecfe302fab2b352afc73d4f8cac8e780b312cbf4bc8223072d9946`.
- `C17-1`: Exit zero with missing direct `Data.List.Elem` import, rejected. `dgamma-raw/l2r108/C17-1/L2R108RunOwnerControls/receipt.json` — `780842547003b8b2ab79705c6bda7554b19105b8172a42463d1de91be1c43e12`.
- `C25-1`: Original endpoint constructor pattern conflicted with the already fixed late source index. `dgamma-raw/l2r108/C25-1/L2R108RunCoreAfterStart/receipt.json` — `1f26bd2604d05ec83b991f6ad38166fb96ea88b474950ce47e788945080c7c7c`.

## Evidence pins

- `dgamma-raw/l2r108/START.md` — `432052a989c21d1a045f85a63f3887c3ab22f079f07c74e8096ef253677a86dc`
- `dgamma-raw/l2r108/entry.txt` — `22e5234fc29433c548206039969d37823cae7e45ccbf51ee4da88e000eaac072`
- `dgamma-raw/l2r108/L2R107-REVIEW-READBACK.md` — `78fd30efff263fc071f1af87e3f9b85c83fc6b0f7a1acadbbe2347e915466687`
- `dgamma-raw/l2r108/historic-source-inventory.tsv` — `3fb5aff1de6cf07291e4c62c74393fa91e4f5bcba0771f18dcad0ca2e34bfd13`
- `dgamma-raw/l2r108/NEXT-LEAD.md` — `d1bb7066123b1a7a69f706aab44fd0624a48b68eecc7efb2a87dcf553697775e`
- `dgamma-raw/l2r108/source-closure.tsv` — `dd566667c3810b908bf3defec8c79ee24fc132347b9ccb3fb72ee0cab9b216bb`
- `dgamma-raw/l2r108/proof-index.json` — `e56916404d57e8a0db345bf46071951dc92518d654b4ffafcb5c10a2340fbf7e`
- `dgamma-raw/l2r108/validation.plan.txt` — `a5e91ce71fce7dd717b06acad5749779b7c3e796b0cc9e089230d8612331f7ee`
- `dgamma-raw/l2r108/validation-groups.json` — `26734e69bc38624b2a6c8bff8325b45a0cfd331b985779299545e432f2d83c54`
- `dgamma-raw/l2r108/validation-index.json` — `a62713397799477e8649706f2ec0413c90d31b6154ea32e72c30aeaccbc39986`
- `dgamma-raw/l2r108/source-gate.others-live.log` — `1591f3bcc39ad75720e096f420027d0423468dfcd65015d5f2cbb12812223f7d`
- `dgamma-raw/l2r108/post-validation-gate.log` — `59b658f95b8b0ba853bcac6d8313b817b228d6820cdf22bd22f6bd63722ca157`
- `dgamma-raw/l2r108/incremental.verify.log` — `74d802eeb7389b1e2942199010063ee2b6776f546c1339faa96dfc30e833f386`
- `dgamma-raw/l2r108/proof-pins.after-D.log` — `fdb03b513a3efa7ded978950b5547a62a2f210e2f5133cb7d164ae0838d751f1`
- `dgamma-raw/l2r108/review.diff` — `85feeb2fbd12d4eeae3001e361aca707e447790216a6fb12247d963bd9a36a55`
- `dgamma-raw/l2r108/d-package/dgamma/receipt.json` — `cd1bcbc9d1483b56735ddd8260a4dff4ba21e28f3d1028a9d53deddaa2eea4b6`
- `dgamma-raw/l2r108/O6-L2R108-AUDIT.md` — `124a27b86d8cc5782dab64ca8a5dab73188b77c86e85f5f64e307cacb8af3063`

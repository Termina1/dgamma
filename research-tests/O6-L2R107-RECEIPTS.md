# L2R107 — native receipt index

Work-relative paths. `proof-index.json` indexes all candidates, their native receipts and streams and every guarded source bind. `validation-index.json` indexes every native and the 207 seed pairs.

| Batch | Starts | Guard GiB | Building | Peak RSS (B) | Monitor `livePeakSum` (B) | First UTC native start | Last UTC terminal receipt |
|---|---:|---|---:|---:|---:|---|---|
| proof | 22 | 18/48 | 22 | 1930166272 | 1930166272 | `2026-12-16T07:24:32.652950+00:00` | `2026-12-16T07:32:59.814656+00:00` |
| incremental D | 17 | 18/48 | 17 | 1926905856 | 4403642368 | `2026-12-16T07:33:45.304655+00:00` | `2026-12-16T07:34:06.660201+00:00` |
| seeded package | 1 | 18 | 0 | 252329984 | 252329984 | `2026-12-16T07:34:13.746996+00:00` | `2026-12-16T07:34:29.755071+00:00` |

Proof caps: 60 s light and 120 s heavy. D caps: 120 s light and 150 s heavy; package cap: 120 s. All proofs and heavy D were serial. Light D groups were checked pairwise transitively import-independent before launch, with at most three processes. The largest sum of final per-target peaks in one group was 4,409,507,840 B (conservative, not a simultaneous sample). Each accepted research check has one own Building, no Error, exit 0 and a fresh TTC.

## Nonpasses

- `A01-1`: Missing direct R105 `DiscoveryInput` import for the request projections. `dgamma-raw/l2r107/A01-1/L2R107SelectedStep/receipt.json` — `692ea629ff0126936fecb75d2dad3d5a1b8f357831d6825caead986711152ecf`.
- `A01-2`: Missing direct R103 `PhysicalDiscoveryResult` import; exit 0 with Error, rejected. `dgamma-raw/l2r107/A01-2/L2R107SelectedStep/receipt.json` — `eaaadedd54b12de00e7928f07cb5f31bc67fb262a1b455cc80012346e05507bb`.
- `A04-1`: Local same-ordinal eliminator captured rigid endpoints; bind fresh endpoint indices. `dgamma-raw/l2r107/A04-1/L2R107SelectedStepDeterministic/receipt.json` — `0442bc5240905f9cc9770f7111dbb97460c92518a77b4146208f2258ad179435`.
- `B05-1`: Erased slot not inferable from reconstructed source; supply its actual `j + 5` explicitly. `dgamma-raw/l2r107/B05-1/L2R107PathFromSlotFreeIteration/receipt.json` — `7ca96f0535281aff9226a1a45fd4159160071c9996ff90fc2dee5d3ece88837a`.
- `B06-1`: Missing direct defining imports on `NoLiteralSuccess` conversion and specify the reached input explicitly. `dgamma-raw/l2r107/B06-1/L2R107SlotFreeTerminal/receipt.json` — `6ff6a5377cf32c97709692cf4b941a482274558f1f0988f9fb7bd3406589e6c3`.

No failures are mathematical refutations. No EXHAUSTED or parked seam reopened.

## Evidence pins

- `dgamma-raw/l2r107/entry.txt` — `f33f031d01753517e6cb0ce11edd0780e7a24a9990629b16558f0698e85984df`
- `dgamma-raw/l2r107/L2R106-REVIEW-READBACK.md` — `f3ff034e6edbbe389207e5d759d43d2f41576c4c3d6894fd47f8345e5e506a33`
- `dgamma-raw/l2r107/historic-source-inventory.tsv` — `3310922d387b0a871a082d1e7dc07dc18251a4138bb7cb4aa6803ea97a547eff`
- `dgamma-raw/l2r107/prior-import-closure.tsv` — `4f340e66b10df1b05f2e818400a83c4679458456b6b9d9c857250f279d3113d9`
- `dgamma-raw/l2r107/NEXT-LEAD.md` — `4b180635c8ebfb2c6ff0600a1a7e06c6c587eb2a124cc005afb21246c8628965`
- `dgamma-raw/l2r107/source-closure.tsv` — `6acd5f59f663c6c60b7678e0944581a72f5e7c34dc3d1aa2f32ef4ada646d2fa`
- `dgamma-raw/l2r107/proof-index.json` — `ba6a85ec8ca84b3381c3a4f95c47645a2c0cbaeddd4df77e0ee457fd69e3099b`
- `dgamma-raw/l2r107/source-blob-index.tsv` — `80e0634c8f44f8cd3e76571d2823a54759686f03ccd571bff18bbfee477d8373`
- `dgamma-raw/l2r107/validation.plan.txt` — `e2d47be274059f63231b0be867475bde593c9ceebb63cd8e3163258e6007f06b`
- `dgamma-raw/l2r107/validation-groups.json` — `cceb58753a9fcf2977bd49e9d63b0d4f31519aa165c140a268aa09b1a3f10dbb`
- `dgamma-raw/l2r107/validation-index.json` — `f2de39c33cce89bcf75831d7df5ea8f3027a3146b33589ef2fe5d2678c7b7742`
- `dgamma-raw/l2r107/source-gate.log` — `c8845f76ddc7cde42a4a8cb48bef0e67c314b6ca8d8c378649d0bbf986a02caf`
- `dgamma-raw/l2r107/post-validation-gate.log` — `89c84558e4196224a4b5d8948f7b00890bb2e409f96fb254bf7c999a1044e1c3`
- `dgamma-raw/l2r107/incremental.verify.log` — `86ee891ce8b419bf93ce247558635196237c71ba979715719f1bdbd74ee50420`
- `dgamma-raw/l2r107/proof-pins.after-D.log` — `1639cbb2683b8d3b8fd4a6f9b69ea5dcf59550e2f89b39f91f92e1db03520d79`
- `dgamma-raw/l2r107/review.diff` — `60f6aab4b0fdc1efecb721de34f60b5ab4c9acf20dfa5e30469f601d0315a51f`
- `dgamma-raw/l2r107/O6-L2R107-AUDIT.md` — `04fb5f03cb10022426de84954801ffe8b063fc5b9b01154e4a41ee846c803edc`
- `dgamma-raw/l2r107/d-package/dgamma/receipt.json` — `1b2074317a54bc08d8e4a3b745775c2bbb469034289a70465798502856a3c9d0`

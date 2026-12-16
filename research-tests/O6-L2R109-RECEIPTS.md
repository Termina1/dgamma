# L2R109 — native receipt index

Work-relative files. `proof-index.json` indexes all starts and guarded source binds; `validation-index.json` includes every validation receipt and all 207 package seed pairs. `validation-groups.json` is the prechecked import-independent partition.

| Batch | Starts | Guard GiB | Building | Peak RSS (B) | Monitor `livePeakSum` (B) | First UTC start | Last UTC terminal receipt |
|---|---:|---|---:|---:|---:|---|---|
| Proof | 62 | 18/48 | 61 | 1391575040 | 1391575040 | `2026-12-16T08:23:45.541718+00:00` | `2026-12-16T08:51:25.408165+00:00` |
| Incremental D | 46 | 18/48 | 46 | 1391165440 | 1391165440 | `2026-12-16T08:52:37.656206+00:00` | `2026-12-16T08:52:57.807301+00:00` |
| Seeded package | 1 | 18 | 0 | 252329984 | 252329984 | `2026-12-16T08:53:09.345746+00:00` | `2026-12-16T08:53:25.491314+00:00` |

Proofs serial, empirical 60–120 s caps. D: 120 s light, 150 s heavy; package 120 s. Heavy D was serial; light batches used at most four pairwise transitively import-independent processes. Largest conservative sum of per-target D peaks in any light group: 2,264,285,184 B. Heavy monitor waiting was logged in B12-1/2/3 and d18; no cross-lane signalling or lock. Accepted research natives: sole own Building, no Error, exit 0 and fresh TTC. The package had zero Building and unchanged 207 seed pins.

## Nonpasses

- `A04-1`: Retire refusal helper omitted explicit dependent action indices. `dgamma-raw/l2r109/A04-1/L2R109DecSuffixRequest/receipt.json` — `cc3b339cd1647a4fab62641fad2aeda72abbc6d5d0edc0cf37c40e6c6b9a7acd`.
- `B01-1`: Empty prefix pattern left a tail variable that was already forced. `dgamma-raw/l2r109/B01-1/L2R109PrefixAvailability/receipt.json` — `772c3efb2861481ab9e2013fca0deed9072afec6c08fd3ea4b846c01cd3191f5`.
- `B06-1`: 90 s timeout before Building on nested fixed-word dependent patterns; fresh-index consumers checked in B06-2. `dgamma-raw/l2r109/B06-1/L2R109RequestedChildPacketInternal/receipt.json` — `a5ca4439923751fb343065f9991a9bca0115dd71f333af842f4b142ab441e9a7`.
- `B09-1`: Missing direct EmptyPayload import; exit 0 with Error correctly rejected. `dgamma-raw/l2r109/B09-1/L2R109WholeExternal/receipt.json` — `146ad7224aa5edc022c574e3a56ee51c2e0ab9ff68156ee72ef1842634ed9c96`.
- `B11-1`: Success-only helper: erased availability family required an explicit lambda motive. `dgamma-raw/l2r109/B11-1/L2R109AssembleWhole/receipt.json` — `91ab2fdba7057e7492c278ecd005ed3ce53f92d35851b4842024e006e238acc8`.
- `B11-2`: Success-only helper: missing direct runtimeSnapshot import. `dgamma-raw/l2r109/B11-2/L2R109AssembleWhole/receipt.json` — `4c0e00492c7218787f2e10abc21d7ec8ca7bc698eee321248e2c67c86bfa44ec`.
- `B11-3`: Success-only helper: missing direct Coeffects.bindings import. EXHAUSTED; no helper retained. `dgamma-raw/l2r109/B11-3/L2R109AssembleWhole/receipt.json` — `92691bcb40df81a28c92aa4f964eae58fdcbdb8682b31140b157a7b5d8642d61`.
- `B12-1`: Public two-refusal producer: missing direct nativeRequests import. `dgamma-raw/l2r109/B12-1/L2R109RunWholeRelocation/receipt.json` — `e157b0177ed311e4d9c6e9eaef97cef06bd14c874c7c73717368d2189987aece`.
- `B12-2`: Missing direct PacketSlot import; exit 0 with Error correctly rejected. `dgamma-raw/l2r109/B12-2/L2R109RunWholeRelocation/receipt.json` — `cb28753c0f79b400c622da1b173d597ce10fa20b0b098eaafa280d10c7bf3b51`.
- `C04-1`: Missing direct suffixDestination import; exit 0 with Error correctly rejected. `dgamma-raw/l2r109/C04-1/L2R109WholeLength/receipt.json` — `04492cdf52782fe597d794989bd6f757aaa8360eefcabc75ac8f0f0fe2535c90`.
- `C07-1`: Missing direct wordAt import for the actual original child observation. `dgamma-raw/l2r109/C07-1/L2R109OldChildSite/receipt.json` — `e55366c463ef7539a3e7f2d1b158183bae0adaf4764a499e1148fb6e8d48336d`.
- `C14-1`: Generic raw-observation inversion: invalid named `Nothing` parameter. `dgamma-raw/l2r109/C14-1/L2R109LocateRawInsertion/receipt.json` — `cc2c7221d36ef65425b23eadfa2ac7b6b6b79f16e6597c681205b1eb5323a34d`.
- `C14-2`: Generic raw-observation inversion: rigid binder in the equality pattern. `dgamma-raw/l2r109/C14-2/L2R109LocateRawInsertion/receipt.json` — `9e0f819b53ae947e87974799b39ae9e1115f5c52e7d634f9ea2da2a51a38e9bb`.
- `C14-3`: Generic raw-observation inversion: unresolved justInjective. EXHAUSTED and reverted; no retry. `dgamma-raw/l2r109/C14-3/L2R109LocateRawInsertion/receipt.json` — `324517aa234ef0f5bc97793f1120f63b603aedd148d5ba2a186a5d274c001df9`.
- `C21-1`: Arithmetic lemma used in reverse for catalog append offset. `dgamma-raw/l2r109/C21-1/L2R109CatalogAppend/receipt.json` — `c8208374aaaff29e53573b372312d6dae30410343ca6564fe314d11fdd566fd0`.
- `C22-1`: Reserved prefix binder in local catalog word proof. `dgamma-raw/l2r109/C22-1/L2R109WholeCatalogSections/receipt.json` — `4665c399e23603b9a020ae58cab386952925ffaee111688912b1b4ab5c0630cf`.

## Evidence pins

- `dgamma-raw/l2r109/PRIOR.txt` — `a2a5e1c718a3283cc6ae3ab1f1e24d82db8b0806a84f219774a80c1b3c8dbcc3`
- `dgamma-raw/l2r109/START.md` — `805bc42fdcc44037f68e321826c203126b13629f14b2dda161794e0989a43552`
- `dgamma-raw/l2r109/entry.txt` — `aeb7462da2f89644817b2c4cd719a80beeca3f080aa25cc3c18fdc01ef70f74a`
- `dgamma-raw/l2r109/historic-source-inventory.tsv` — `e36af920fac445963ce5e9613d4710b184c3ee2f5a08276b33cbed8358293083`
- `dgamma-raw/l2r109/source-closure.tsv` — `5dd77480a441d126b9738b8ccf02c732928f2d3f4a0b0fa93288b24b74d9601c`
- `dgamma-raw/l2r109/proof-index.json` — `42d10566af0d4f0774a60fc2ee226a98a23b1e5b0d6a8cae5c88cc73d304d5ef`
- `dgamma-raw/l2r109/validation.plan.txt` — `b3691ec0178de1483afec41298ff569358a7b4ff71a626f888b7dae3d36cb9f2`
- `dgamma-raw/l2r109/validation-groups.json` — `1dcce9ac837189940d2f4a51089dacca541a598f11184b7223984d73166275de`
- `dgamma-raw/l2r109/validation-index.json` — `f06bdefa18948a8a8b81802a3492ff82238828b79efb9a87237adbe18e088548`
- `dgamma-raw/l2r109/source-gate.others-live.log` — `a9344066d42491d51ad5ae94263998128a36903b6d5dc993799720467d54e569`
- `dgamma-raw/l2r109/post-validation-gate.log` — `d0e60b73609ea04466c137726e20ac0686b05b41b59fa0a7d0ddf773cd9e7f4c`
- `dgamma-raw/l2r109/incremental.verify.log` — `865a3df05691991d30873b1d4987cd5a71ce0f44d7404ae03e8b734a553ff2cc`
- `dgamma-raw/l2r109/proof-pins.after-D.log` — `c09be38eb93663f8e4886a5361569403df81613485d639308bcdd3550a7b87a2`
- `dgamma-raw/l2r109/review.diff` — `7f9eb0e038654a458e8ee613cf1c162d6a8e173b1d2a99d3e048cf04dbe9df3a`
- `dgamma-raw/l2r109/d-package/dgamma/receipt.json` — `8e3a35d5f5d184ce3342ac9897064b3eaaad1f1c475a9bf7486c2a91c31bd316`
- `dgamma-raw/l2r109/AUTHORIZATIONS.md` — `9f3322a4e5c605ae757443318df6404dcb12be3b9afc28bd050e69bf8c8a519b`
- `dgamma-raw/l2r109/NEXT-LEAD.md` — `354a28c1529dce6d2ab7bc338e529d22bf5e7c38c1b57f4b7200201957ac7eda`
- `dgamma-raw/l2r109/O6-L2R109-AUDIT.md` — `83255729141ffdb3cc04acac0c87f3213266a17b2ef48316ab75abb6e2b06826`

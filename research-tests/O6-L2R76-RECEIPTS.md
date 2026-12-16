# L2R76 — receipt index

Work-relative paths. `proof-index.json` maps all real proof starts to exact native receipts, candidate bytes by SHA, raw output/RSS hashes and guarded commits (successes only). `source-blob-index.tsv` maps the 44 Git blobs to proof and validation pins. `validation-index.json` records the exact closure and the package receipt pins all 207 package sources/TTCs.

| Batch | Natives | Jobs cap | Guard GiB | Own Building | Peak RSS (B) | Max sampled live peaks (B) | Last end UTC |
|---|---:|---:|---:|---:|---:|---:|---|
| `d-package` | 1 | 1 | 18 | 0 | 252,329,984 | 252,329,984 | `2026-12-15T15:05:54.170607+00:00` |
| `d-01-heavy` | 44 | 1 | 48 | 44 | 1,699,102,720 | 1,699,102,720 | `2026-12-15T15:06:58.302995+00:00` |

Proof natives serial, guard 48 GiB and per-native 150 s cap. Units A/B/C used 8/14/26 started micros, 12/22/37 starts and 7/13/24 binds. Peak proof RSS 2,254,864,384 B; first start `2026-12-15T14:37:28.890047+00:00`, last end `2026-12-15T15:05:10.577583+00:00`. Credited proofs/validation: sole own Building (quiet package separate), exit 0, no Error, fresh TTC for each target. Three exit-0 Error rejects: `b05-1`, `b05-2`, `c18-1`; 24 other rejects exited 1. No duplicated validation, V, FULL or production/unchanged dependency rebuild. Package + proof + D = 116 actual native starts. The monitor recorded a wait before C08-1; no overlapping heavy native is inferred. Own lane processes were reaped before staging this index.

## Exact evidence pins

- `dgamma-raw/l2r76/START.md` — `39886a407f6d07afd97b83e202a2289524d2c751e77f6106ecc9e4f3f644ec70`
- `dgamma-raw/l2r76/prior-review.md` — `9d4544da0c8ecdbfd7505774f5a52063f43662b316ab8e2844066fda3a8bde05`
- `dgamma-raw/l2r76/O6-L2R76-AUDIT.md` — `85891b314ebd69b3c396d688b67aabdd35fa29ae83b3c09fc067d45b0b95ced0`
- `dgamma-raw/l2r76/proof-index.json` — `f96488658d3f82b9531876587cbe043e40fc134f27ad3af574ca6fd77b8654dd`
- `dgamma-raw/l2r76/source-blob-index.tsv` — `c5c57e981945b5baf09965806be5f109c3284c2aa9dd00b6ab0474d9f8b7d860`
- `dgamma-raw/l2r76/validation.plan.txt` — `d6ccd078b6c4dec8d3612da66919fb193ff4abaf88b6899bad8c3cebf3218d39`
- `dgamma-raw/l2r76/validation-index.json` — `7eec4a4ba00137ba36202540039c814d654c171fada24505cdcfbe867420994f`
- `dgamma-raw/l2r76/evidence-summary.json` — `5a368abb1c329967896a7f77dab18e6e15db5f12f96a7662e1620faf2c64621b`
- `dgamma-raw/l2r76/final-source-gate.log` — `230680fa4256145cc56cf758ecc125986d061136240767d65944989e7fdc295b`
- `dgamma-raw/l2r76/post-validation-gate.log` — `c27278089e2c9b7952496b17ede7933c962b037e03ed2a8850fa86e045183265`
- `dgamma-raw/l2r76/incremental.verify.log` — `4f1610e71316dc29bdd718a9118687b2f10181a0d9b72ccd2262bced75c43277`
- `dgamma-raw/l2r76/proof-pins.verify.log` — `abfb5fd597a56200576047e53b5bf135558248b55ff6a60b723ec6a2e10c0a4c`
- `dgamma-raw/l2r76/d-package/dgamma/receipt.json` — `ba7dd3b4ba4740736c7b93e6ea2ced17085737ccf69917091427cd9d4f96b3e3`
- `dgamma-raw/l2r76/d-01-heavy/result.json` — `21149ef3a9541a2a1a65b9d452477d5c5db462199f964fc8fd2c49ec0d7c1087`
- `dgamma-raw/l2r76/d-package.monitor.log` — `e21e8047e6616130fd17ec12501d4955e240228f7d80afd619d5d203d600b212`
- `dgamma-raw/l2r76/d-01-heavy.monitor.log` — `a70b54bbfb34cdda6eb2fc90581fb2e5b9d3b905b591ae285c1f86e7b76f0077`

# L2R78 — receipt index

Work-relative paths. `proof-index.json` maps all real starts to their exact receipts, candidate bytes by SHA, raw output/RSS hashes and guarded commits (successes only). `source-blob-index.tsv` maps the 49 current Git blobs to proof and validation pins. `validation-index.json` pins the exact closure; the seeded package receipt pins all 207 package sources/TTCs.

| Batch | Natives | Jobs cap | Guard GiB | Own Building | Peak RSS (B) | Max sampled live peaks (B) | Last end UTC |
|---|---:|---:|---:|---:|---:|---:|---|
| `d-package` | 1 | 1 | 18 | 0 | 252,329,984 | 252,329,984 | `2026-12-15T16:36:39.436108+00:00` |
| `d-01-heavy` | 49 | 1 | 48 | 49 | 2,110,488,576 | 2,110,488,576 | `2026-12-15T16:38:26.163753+00:00` |

Proof natives serial, guard 48 GiB and per-native 150 s cap. Units A/B/C used 23/12/17 micros, 28/12/19 starts and 23/12/17 binds. Peak proof RSS 2,361,851,904 B; first start `2026-12-15T16:12:13.290602+00:00`, last end `2026-12-15T16:35:52.048635+00:00`. Credited natives: sole own Building (quiet package separate), exit 0, no Error, fresh TTC. Four exit-0 Error rejects: `a13-1`, `a14-1`, `c06-1`, `c16-1`; three exit-1 diagnostics: `a03-1`, `a09-1`, `a23-1`. No V, FULL or unchanged dependency rebuild. Package + proof + D = 109 actual native starts. Seven proof monitors waited for an older declared-heavy monitor, not overlapping heavy natives. No native candidate at the post-validation gate.

## Authorized import-only supersessions

| Source | Old attempt / source SHA-256 | Current attempt / source SHA-256 |
|---|---|---|
| `L2R78FinishOldCatalog` | `c03-1` `c8946352a18b0cff0f6e1b54e3a9b257f5ffca15e5c9222f8ea507a6a505ef92` | `c08-1` `d81d96c1d62be7dbda454aa2812b1f2b0c46089a284fe66d52494686515b49cd` |
| `L2R78FinishNewCatalog` | `c04-1` `ec0b52c84296ccafe09191f69d729ed00667cb5f479aac3017cdb0dd69191ef3` | `c09-1` `9ebcea6bebd805c5a36e43e7974b90e8630b2d8d885a524144476ebcfc731e31` |
| `L2R78SameFinishRank` | `c06-2` `475d50db3a4d592b6a9a364578abfb776fb7a73fd266e0c4c3ad1ab7dd052ce9` | `c10-1` `581adba17bc9729dc19a35a185468328485faa36cc5ad1ed89b53511107a29ed` |

The superseded proof receipts remain historical pins, not current validation credit. The current 49 proof receipts verify separately.

## Exact evidence pins

- `dgamma-raw/l2r78/start.md` — `d3059b81677937e7b5314ce9dd7d48c852a413ca02f97e6c68bde8facb6a412c`
- `dgamma-raw/l2r78/l2r77-review-readback.md` — `a92c3ea59d535f53be88fada4f37c7e4e4e3749f2c29ab8062bae0020373884b`
- `dgamma-raw/l2r78/l2r77-p2.md` — `6edba843f34d1876fb70e467e4abc68434c660501c230f9ecb9bcdfe70fceeeb`
- `dgamma-raw/l2r78/finish-dictionary-boundary.md` — `d9ad4f81c171b933336038d789d313c9180cba5d36602c2c1cc6ebff1d11ddc2`
- `dgamma-raw/l2r78/O6-L2R78-AUDIT.md` — `4519bb3f5c6e70a611890f1a311108faf6f030f1f05ea25cac6190c3a03d931b`
- `dgamma-raw/l2r78/proof-index.json` — `166bdcc7e1453aaf89141a94a8b900e94fd7c866faa2428c61c4fb1a671e54ba`
- `dgamma-raw/l2r78/source-blob-index.tsv` — `46c158fe62746ec06231f913855eacf0d0b18963f4a337cbeeb9302ae1da1e4c`
- `dgamma-raw/l2r78/validation.plan.txt` — `55f85d4bf930e8f3ddbe755098e3ff91ccee6d1e4fb2385dd6cb31cef2e7a700`
- `dgamma-raw/l2r78/validation-index.json` — `0b47e5c17ad177e84365f8dbeacebaf452809bff383660a28bf644c88064ba39`
- `dgamma-raw/l2r78/evidence-summary.json` — `97c1ead6775939793985736a593b2972e9fe96d509171b25d4618c0f0dc0807a`
- `dgamma-raw/l2r78/final-source-gate.log` — `15c75d1499e63f0da049281ece0342712e8c81d0083fe594e26380c02f177173`
- `dgamma-raw/l2r78/post-validation-gate.log` — `e12953a79fdb3087db7da02017bb6870eed88881f55cffbd502225bdc0644379`
- `dgamma-raw/l2r78/incremental.verify.log` — `cb2acb4e46d3c2642776ed79dddaafe4f0b0c3438e150d1706a47a541a48805d`
- `dgamma-raw/l2r78/current-proof-pins.verify.log` — `eb673853b982c94d35953d23c13dbb80909b6b3b207950b88018e1159b6ae9da`
- `dgamma-raw/l2r78/d-package/dgamma/receipt.json` — `c088638a0d518fd0eb6b4694853c99bfa552683a377e51c01e50144ad0cf98c1`
- `dgamma-raw/l2r78/d-01-heavy/result.json` — `24c55aa12ffa65392632089b0060618308d320200cd1cdd5414cd8818a403b47`
- `dgamma-raw/l2r78/d-package.monitor.log` — `067691f6621338cb25fbdd5d26ad95d6540dece8a8d4a5977f512cb850c9bb8c`
- `dgamma-raw/l2r78/d-01-heavy.monitor.log` — `a57d32ab6f9ad3d163c4c7799a298014631ff2a003502150f805b68aae1438b3`

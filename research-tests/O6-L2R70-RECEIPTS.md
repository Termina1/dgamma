# L2R70 — receipt index

Work-relative paths. `proof-index.json` enumerates 69 authentic starts, 43 guarded binds and 26 nonpasses. `source-blob-index.tsv` maps each bound source to exact parent, commit, blob, source/TTC hashes and receipt. `validation-index.json` pins all validation targets and all 207 package seeds. No credit for failures or interrupted starts. All 43 successful proof TTC hashes match D.

| Batch | Natives | Jobs | Guard GiB | Own Building | Peak RSS (B) | Max sampled live peaks (B) | Last end UTC |
|---|---:|---:|---:|---:|---:|---:|---|
| `d-package` | 1 | 1 | 18 | 0 | 252,329,984 | 252,329,984 | `2026-12-15T11:05:42.155192+00:00` |
| `d-01-light` | 4 | 4 | 18 | 4 | 301,465,600 | 301,465,600 | `2026-12-15T11:06:01.958356+00:00` |
| `d-02-heavy` | 1 | 1 | 48 | 1 | 313,606,144 | 313,606,144 | `2026-12-15T11:07:41.571127+00:00` |
| `d-03-light` | 6 | 4 | 18 | 6 | 321,830,912 | 321,830,912 | `2026-12-15T11:07:44.762592+00:00` |
| `d-04-heavy` | 2 | 1 | 48 | 2 | 1,673,363,456 | 1,673,363,456 | `2026-12-15T11:07:53.080556+00:00` |
| `d-05-light` | 3 | 4 | 18 | 3 | 2,174,402,560 | 3,601,186,816 | `2026-12-15T11:07:55.039715+00:00` |
| `d-06-heavy` | 5 | 1 | 48 | 5 | 5,938,692,096 | 5,938,692,096 | `2026-12-15T11:08:27.032809+00:00` |
| `d-07-heavy` | 5 | 1 | 48 | 5 | 4,424,417,280 | 4,424,417,280 | `2026-12-15T11:08:53.508245+00:00` |
| `d-08-heavy` | 5 | 1 | 48 | 5 | 5,070,307,328 | 5,070,307,328 | `2026-12-15T11:09:28.034810+00:00` |
| `d-09-heavy` | 5 | 1 | 48 | 5 | 5,794,856,960 | 5,794,856,960 | `2026-12-15T11:10:54.422800+00:00` |
| `d-10-heavy` | 5 | 1 | 48 | 5 | 6,006,816,768 | 6,006,816,768 | `2026-12-15T11:12:24.937954+00:00` |
| `d-11-heavy` | 2 | 1 | 48 | 2 | 6,420,529,152 | 6,420,529,152 | `2026-12-15T11:13:22.780789+00:00` |

## Exact evidence pins

- `dgamma-raw/l2r70/prior-seal.txt` — `5a699c76154f3cd48b0bd2ce3936894f0b23e243e436f8f99c5c9cfc92f3a915`
- `dgamma-raw/l2r70/l2r69-review-addendum.md` — `7f7e5fd89437331e65eee8579f191b28157864ee711d849f5d2e063f57b6076b`
- `dgamma-raw/l2r70/proof-index.json` — `cd671a6434b58a413d6b426eb524207b692e4cf3016868f9259341635707574e`
- `dgamma-raw/l2r70/source-blob-index.tsv` — `841b43870c85c5eedd39360db1dcfbb4c149ef9cc32be64a8af7280c5c77663c`
- `dgamma-raw/l2r70/final-source-gate.log` — `c61c98de165e1d7cf24677e1b8558aae18530a1e95a6dfe578275d02145680fa`
- `dgamma-raw/l2r70/validation.plan.txt` — `2a46fbd66f89ede45bda983dd546da453270bd680c48c517302178e2d34f8df5`
- `dgamma-raw/l2r70/validation-batches.json` — `67151e5d454e699ab299e7c4460552755ab5178b8952ce6915d1c517786dda08`
- `dgamma-raw/l2r70/validation-index.json` — `a63fe200875fab90c75cb2ca13f7a8cfd10cc0e2a6e75fe05b1e21798bb10862`
- `dgamma-raw/l2r70/evidence-summary.json` — `f45bdc1c667fcc1cbca3aa9f8e3386c8cc7ce292ddf84c9bb78d17b1bc39a2e2`
- `dgamma-raw/l2r70/incremental.verify.log` — `f640e40a220524836a489b7e798fb910a98db77b624ac3fe42c298229a5e812b`
- `dgamma-raw/l2r70/d-package/dgamma/receipt.json` — `e598afe8055b8b2d30cc65e1845c65f9c3b7bd30d7c7f6686ad020d2025ec5a3`
- `dgamma-raw/l2r70/C12-prime/L2R70PresentInOriginalOrder/receipt.json` — `fde3d5958c59d257ebd20bf707adf749919b5e90fc3d13f8139cf72cb8f51d6b`
- `dgamma-raw/l2r70/C23-final-reverted.idr` — `41536008df301f8e5e217a52af74dc7c2d4b6e97c6d0f79e79bbb58e077e784a`
- `dgamma-raw/l2r70/C23-1/L2R70ContinuedOriginalPlacement/receipt.json` — `4d3370c941a3b0599d88eb1734e054d63ceeae7e51cf5093692a1eb703428039`
- `dgamma-raw/l2r70/C23-2/L2R70ContinuedOriginalPlacement/receipt.json` — `bf722c57d3845a916842a3f73ffd1acd3258c54520b88743650f6029e3c824e6`
- `dgamma-raw/l2r70/C23-3/L2R70ContinuedOriginalPlacement/receipt.json` — `55b11be138a30dde8485a3731de2ea15ab8e48887219bfd8ec01022ca0c88fc4`

The 26 proof nonpasses were 17 exit-one diagnostics, five exit-zero diagnostics (all had `Error`), three timeouts and one RSS stop. C21-1 timed out; C21-2 checked with the consumer abstract over the native tape before specializing. C12-3 was reverted after its single `Integer`/`Nat` diagnostic; C12′ pins the exact predecessor SHA `75d88fd00641541e8f6c23afb6b9e712d3776e515064dae8e60bff7af1c07fe1` with only the local explicit `List Nat` type annotation authorized by the supervisor. C23 attempts consumed 151.282 s/47,881,404,416 B and 150.365 s/38,748,438,528 B (timeouts), then 126.185 s/52,106,887,168 B (48 GiB RSS guard); no own Building, no qualification and no logical refutation. No proof start showed a foreign dependency `Building`. Raw runner outputs, RSS traces and monitor waits are retained. Max live peaks are sampled observations; `jobs` is the scheduler limit, not a claim that all configured slots overlapped.

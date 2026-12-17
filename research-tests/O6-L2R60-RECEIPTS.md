# L2R60 — receipt index

Work-relative paths. `r60-validation-index.json` enumerates **every** native validation receipt and its SHA-256, source/TTC/stdout/stderr pins, RSS, exit and owned Building. Package seed pins are in its one native receipt.

| Group | Targets | Guard | Owned Building rows | Peak native RSS (B) | Max live lane peak sum (B) | Last end UTC |
|---|---:|---:|---:|---:|---:|---|
| `d-package` | 1 | 18 GiB | 0 | 252,329,984 | 252,329,984 | `2026-12-14T19:57:00.734891+00:00` |
| `d01-light` | 34 | 18 GiB | 34 | 1,580,351,488 | 1,877,245,952 | `2026-12-14T19:57:16.301448+00:00` |
| `d02-heavy` | 25 | 48 GiB | 25 | 6,131,449,856 | 6,131,449,856 | `2026-12-14T20:45:41.190821+00:00` |
| `d03-light` | 3 | 18 GiB | 3 | 2,207,268,864 | 2,207,268,864 | `2026-12-14T20:45:53.150299+00:00` |
| `d04-heavy` | 3 | 48 GiB | 3 | 6,389,956,608 | 6,389,956,608 | `2026-12-14T20:49:24.702186+00:00` |

## Exact evidence pins

- `dgamma-raw/l2r60/INHERITED.md` — `b1dcb6d15a42c144e0214790453b7676706ff4e1997dbe8932bd758b0de99e81`
- `dgamma-raw/l2r60/M-P2.md` — `cef0c8c9659d631092aed21e9dc2654adf419052ae3ab361c1e7556d68228c43`
- `dgamma-raw/l2r60/A06-prime-approval.md` — `5bd7d13e17c29a7a5b299ff0ee59cfc1ab82fc996404d89455a70f52ca63f829`
- `dgamma-raw/l2r60/C02-representation-ruling.md` — `e3d0575c124287c68cbe8652b857679d993c641c65d63f909c3357220d3342a9`
- `dgamma-raw/l2r60/C08-C09-conversion-ruling.md` — `1d9d5ceb66202f88d23ec338e0d53cdffa6de1d42b10bba8237d17a295f05303`
- `dgamma-raw/l2r60/SOURCE-CLAIMS-CHECKED.md` — `e2a0e9fd197b36ee65ee44e408c8961034240cd512f4f42c4e49c147c848434e`
- `dgamma-raw/l2r60/r60-source-history.log` — `2d8741e42fa40f5a7b7bb0c152cb67125ae2a4cc9770101de478fe043368460a`
- `dgamma-raw/l2r60/r60-bulk-source-index.tsv` — `699daddb70b3f496ff308972747fa4d24d0e548f00b62e90931bcc1125e3e436`
- `dgamma-raw/l2r60/r60-source-receipt-index.json` — `01b0d235b1d174823845b919a2a2ddc7821894a04421f5dff7aff16a4d80318e`
- `dgamma-raw/l2r60/r60-proof-summary.json` — `f35940595b12b67f0c780876945487ec93ae1417f3dfc2c888db7e9c58930fa3`
- `dgamma-raw/l2r60/r60-source-gate.log` — `9d75a4c42079db38d636213999218ddadbf68bce0a989c68f221111bce566844`
- `dgamma-raw/l2r60/r60-validation.plan.txt` — `41fa3df74243b54b0db66822f1825d5910006863b75cbf914f5d3309bdedbe5c`
- `dgamma-raw/l2r60/r60-validation-batches.json` — `f039dc201256ec77ab9e0bdb304317b0ec055fc7984567d6bc9400b1c5cce513`
- `dgamma-raw/l2r60/r60-validation-summary.json` — `0b8ad5e21b9f9f06d5093841bcb3d5115fea8fa09570db68966a10e45ae180f3`
- `dgamma-raw/l2r60/r60-validation-index.json` — `98bdcd3e66ce62fdea0f64825be849d2e033bc448f0da0df955a20cb4ef5fbbd`
- `dgamma-raw/l2r60/r60.verify.log` — `5fb12e3654340d6b13a3c1509a055c58fca4206a7778daff3e8fcd57fc5738fb`
- `dgamma-raw/l2r60/r60.git-gate.log` — `fb72c06b0ce609a2ba0ff92c3def958dbf401291203271eab5254f513e33d8b6`
- `dgamma-raw/l2r60/d-package/dgamma/receipt.json` — `0d59ee79e3d0fe6f9eb401151d5072ad3f38ec03aed7ce3d62328fa8181d9d9f`
- `dgamma-raw/l2r60/d01-light/result.json` — `2fd9b8b5a3c0d45b1037823ff28d634c05068b8c018b0518e65d9e48a37509e3`
- `dgamma-raw/l2r60/d02-heavy/result.json` — `054fe6b7b67c92d05c98f715b7482a27126dc65bffb51658632695eb4bb4db74`
- `dgamma-raw/l2r60/d03-light/result.json` — `277d26405b09bd2ed4dd2b584193627a85ddcffd9bad110f80a2c9fd908949d5`
- `dgamma-raw/l2r60/d04-heavy/result.json` — `8190007d312026308f63b5e5ffe1753874133aadb40788fb93b0f7112cc9a3d0`

All 111 proof starts (including the 45 rejected snapshots) are separately pinned and attributed in the source receipt index. Historical C08 is retained there; the final altered C08 source and TTC are the fresh D pins.

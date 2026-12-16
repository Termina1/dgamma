# L2R72 — receipt index

Work-relative paths. `proof-index.json` indexes 71 real starts, 55 guarded binds and 16 rejected checks. `source-blob-index.tsv` maps the exact commit, blob, source/TTC pins, proof receipt and matching D receipt for each path. `validation-index.json` pins all validation targets and all 207 package seeds. No credit for failures.

| Batch | Natives | Jobs cap | Guard GiB | Own Building | Peak RSS (B) | Max sampled live peaks (B) | Last end UTC |
|---|---:|---:|---:|---:|---:|---:|---|
| `d-package` | 1 | 1 | 18 | 0 | 252,329,984 | 252,329,984 | `2026-12-15T12:38:28.945005+00:00` |
| `d-01-light` | 3 | 4 | 18 | 3 | 246,333,440 | 246,333,440 | `2026-12-15T12:38:29.916696+00:00` |
| `d-02-heavy` | 1 | 1 | 48 | 1 | 235,356,160 | 235,356,160 | `2026-12-15T12:40:24.461393+00:00` |
| `d-03-light` | 3 | 4 | 18 | 3 | 247,119,872 | 247,119,872 | `2026-12-15T12:40:25.217741+00:00` |
| `d-04-heavy` | 1 | 1 | 48 | 1 | 241,057,792 | 241,057,792 | `2026-12-15T12:40:26.043787+00:00` |
| `d-05-light` | 2 | 4 | 18 | 2 | 252,280,832 | 252,280,832 | `2026-12-15T12:40:26.810343+00:00` |
| `d-06-heavy` | 2 | 1 | 48 | 2 | 287,064,064 | 287,064,064 | `2026-12-15T12:40:28.271763+00:00` |
| `d-07-light` | 1 | 4 | 18 | 1 | 262,914,048 | 262,914,048 | `2026-12-15T12:40:29.048762+00:00` |
| `d-08-heavy` | 2 | 1 | 48 | 2 | 284,524,544 | 284,524,544 | `2026-12-15T12:40:30.882528+00:00` |
| `d-09-light` | 2 | 4 | 18 | 2 | 281,608,192 | 281,608,192 | `2026-12-15T12:40:31.683619+00:00` |
| `d-10-heavy` | 3 | 1 | 48 | 3 | 287,768,576 | 287,768,576 | `2026-12-15T12:40:33.487363+00:00` |
| `d-11-light` | 1 | 4 | 18 | 1 | 281,460,736 | 281,460,736 | `2026-12-15T12:40:34.356881+00:00` |
| `d-12-heavy` | 34 | 1 | 48 | 34 | 1,792,868,352 | 1,792,868,352 | `2026-12-15T12:40:59.444865+00:00` |

## Exact evidence pins

- `dgamma-raw/l2r72/entry.json` — `308e26750aa41c26baaa52b11a5b1727bcdd7150967d41b2402f985c9fec8a3b`
- `dgamma-raw/l2r72/prior-review-note.md` — `4c5fb51d2d114b0ec302e82c87ceddfbc1e9bae1e9569ec64310012b6337b311`
- `dgamma-raw/l2r72/proof-index.json` — `94df129462f8bee4c69c4cb2865274635ecaca3e51582ec567b6fbc68050a18a`
- `dgamma-raw/l2r72/source-blob-index.tsv` — `27d4e6e7e0d7a211349ca56154132832c12af2d472a0d48771e58e7f9f9a3bb5`
- `dgamma-raw/l2r72/final-source-gate.log` — `cf0f70c7afd094c96720606e9d487e06b9c18a46d61891a882f204dd95677356`
- `dgamma-raw/l2r72/validation.plan.txt` — `e9ca04d9774ced2d45addff7f1fa76934f8fb40465fd0d591600413fd90c8572`
- `dgamma-raw/l2r72/validation-batches.json` — `018139863759396801cdd9777e48c58df3982a4a609a5ffae270d08d3281748d`
- `dgamma-raw/l2r72/validation-index.json` — `d0363dd3a498468bd8981defa7a608909dd55b7045110e26272a0683dad2da36`
- `dgamma-raw/l2r72/evidence-summary.json` — `b72a080e389953b705bf2f1bc9fc6d20c5750aa8b713075aab77d7f1dfed9e66`
- `dgamma-raw/l2r72/incremental.verify.log` — `7cd426c80ea0c6964077c62dbe2662e10db3f176e5ddfd559bc8b109a34f93ce`
- `dgamma-raw/l2r72/d-package/dgamma/receipt.json` — `decc97837cb5133ab0c970dcda5c35d14d9f0c81b7614e1743ee21884d87f375`
- `dgamma-raw/l2r72/B20-STOP.md` — `7a706b80edd80861396f01a0ecf4e2d86a95a4bceaf8aee8915cc238cb876f70`
- `dgamma-raw/l2r72/B20-final-reverted.idr` — `db6e35a8992636d10dbccf0df14718a2735d5caeadb3161c8a0a23af5b78bafd`

One `Building` per D target; all proof/D TTC SHAs match. Light `jobs` is a limit, not a claim that four natives overlapped. Heavy validation waited before the first D02 native (monitor log); no interruption or overlap claim. Native timing, stdout/stderr and monitor logs remain raw.

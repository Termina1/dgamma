# L2R69 — receipt index

Work-relative paths. `proof-index.json` enumerates 76 authentic starts, 55 guarded source binds and 21 nonpasses. `source-blob-index.tsv` maps each bound source to exact parent, commit, blob, source/TTC hashes and receipt. `validation-index.json` pins all validation targets and all 207 package seeds. No credit for failures or interrupted starts. All 55 successful proof TTC hashes match D.

| Batch | Targets | Jobs | Guard GiB | Own Building | Peak RSS (B) | Max live peaks (B) | Last end UTC |
|---|---:|---:|---:|---:|---:|---:|---|
| `d-package` | 1 | 1 | 18 | 0 | 252,329,984 | 252,329,984 | `2026-12-15T09:44:02.593004+00:00` |
| `d-01-light` | 26 | 4 | 18 | 26 | 1,727,463,424 | 2,864,316,416 | `2026-12-15T09:44:09.042786+00:00` |
| `d-02-heavy` | 3 | 1 | 48 | 3 | 1,724,891,136 | 1,724,891,136 | `2026-12-15T09:44:13.945437+00:00` |
| `d-03-light` | 2 | 4 | 18 | 2 | 2,136,555,520 | 3,537,977,344 | `2026-12-15T09:44:15.828532+00:00` |
| `d-04-heavy` | 5 | 1 | 48 | 5 | 5,911,166,976 | 5,911,166,976 | `2026-12-15T09:46:19.552753+00:00` |
| `d-05-heavy` | 5 | 1 | 48 | 5 | 5,714,690,048 | 5,714,690,048 | `2026-12-15T09:48:01.101445+00:00` |
| `d-06-heavy` | 5 | 1 | 48 | 5 | 5,671,370,752 | 5,671,370,752 | `2026-12-15T09:49:48.407851+00:00` |
| `d-07-heavy` | 5 | 1 | 48 | 5 | 5,635,260,416 | 5,635,260,416 | `2026-12-15T09:52:58.832970+00:00` |
| `d-08-heavy` | 4 | 1 | 48 | 4 | 8,585,756,672 | 8,585,756,672 | `2026-12-15T09:54:11.300350+00:00` |

## Exact evidence pins

- `dgamma-raw/l2r69/ENTRY.txt` — `e4af671a0ac3887459aa9ea1e63b5d2a5ccb894e65ba7f102f1b17512d823ade`
- `dgamma-raw/l2r69/proof-index.json` — `2e3745e5ca68523d4c6d8350a5edd0bf57b35a7ab0b700c04887960287c084bd`
- `dgamma-raw/l2r69/source-blob-index.tsv` — `4f1df29bf5374e2970ab0b563c8c85c55ebb4b808ff655f98b807b16b39322a1`
- `dgamma-raw/l2r69/final-source-gate.log` — `5cff509961d8e67d76c05ac1f11eb58f3f29b4bc226f3a562dbfdc26888fe633`
- `dgamma-raw/l2r69/validation.plan.txt` — `a74bf3c42c9cbdfb3cf76a4ff0aa8fc3751a7c4ed40445cb7155cf9fe8c4f975`
- `dgamma-raw/l2r69/validation-batches.json` — `095f4708ff30a82fae44d4d25f9c99289a6822452dd9e2614a7285ed8f4673fe`
- `dgamma-raw/l2r69/validation-index.json` — `3f00230adc172bff682e45f1b53be31b85e246008663e6934353bb2b4cb4dbb8`
- `dgamma-raw/l2r69/evidence-summary.json` — `ab05d9a01b011442996fc69704a96fd5df948b427333022c12bf6a25674d6f42`
- `dgamma-raw/l2r69/incremental.verify.log` — `35962a3585aa64f815414ce520c3d63b311e6441e926f15e2b172dd8e1394217`
- `dgamma-raw/l2r69/d-package/dgamma/receipt.json` — `59de1020f59586f864c30d97266a956672b6ffb4bfa3c980f3db354f6d21ebf7`
- `dgamma-raw/l2r69/A01-3/L2R69SameNativeCut/receipt.json` — `aabb6501b6ca5af9a09327fa4cb899e8e818d38c835c19be018d52637aff5bc3`
- `dgamma-raw/l2r69/A04-3/L2R69WholeRootRow/receipt.json` — `93fc3e175ea424b555c8683c869d431ec0911dc844bb7ed6a521c4222368d97a`

The 21 proof nonpasses were 15 exit-one diagnostics, three exit-zero diagnostics, the A04-3 RSS stop and two B16 timeouts. Neither exhausted A attempt was a mathematical refutation. B16-3 passed with a consumer abstract over the native tape before specializing it to the fixture. The frozen private Child7 guard was not exported or edited; its successful proof uses the public native insert-plan view. No proof start rebuilt a dependency. Monitor-native stdout/stderr, spawn records, RSS traces and any heavy-slot waits remain in raw; independent house review is not counted as a validation receipt.

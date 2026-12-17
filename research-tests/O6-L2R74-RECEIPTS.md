# L2R74 — receipt index

Work-relative paths. `proof-index.json` indexes all 67 real proof starts with original receipt/log/RSS pins, outcomes and guarded commits. `source-blob-index.tsv` maps the 46 exact current source blobs and their proof/D TTC pairs. `validation-index.json` pins the exact closure and the 207 package seeds. No credit for failures or superseded current pins.

| Batch | Natives | Jobs cap | Guard GiB | Own Building | Peak RSS (B) | Max sampled live peaks (B) | Last end UTC |
|---|---:|---:|---:|---:|---:|---:|---|
| `d-package` | 1 | 1 | 18 | 0 | 252,329,984 | 252,329,984 | `2026-12-15T14:01:02.287275+00:00` |
| `d-01-heavy` | 46 | 1 | 48 | 46 | 1,754,431,488 | 1,754,431,488 | `2026-12-15T14:01:52.999050+00:00` |

Proof natives were serial at declared 48 GiB (peak 1,749,221,376 B). Units A/B/C used 16/17/15 micros, 24/22/21 starts and 16/16/15 guarded binds respectively. Each credited native had one own Building, exit 0, no Error and fresh TTC. The 46 current proof/D source and TTC SHA-256 pairs agree. A01-2 was valid then and superseded; its original receipt and exact committed blob are retained but no longer the current TTC. Rejections: 15 exit 1 plus 5 exit 0 with Error (A09-1, B02-1, B11-1, C08-1 and C08-2). No dependency rebuild, V, timeout, RSS stop or FULL. Process notes record the two pre-native guard/launch corrections and C03 bind-log placement correction; none adds a receipt.

## Exact evidence pins

- `dgamma-raw/l2r74/START.md` — `f0758546ccaf7bc599b3642b3d8d1dd4bb6dd94dc858ad09befa83a5767b2937`
- `dgamma-raw/l2r74/REVIEW-P2.md` — `148d6eb74b8ed9a2f6c301713fe588abcf0fa1047b125a92e112a3928114de93`
- `dgamma-raw/l2r74/STOP-AND-APPROVALS.md` — `7e02a51b17d489f2e368d22e51d4248fcae6d0b4d8a66787355c7c16c5dcac68`
- `dgamma-raw/l2r74/PROCESS-NOTES.md` — `fb58bfe90deeabfdc8fb4b18fdfb0137e0c663820824993dbcaa176ab00c6869`
- `dgamma-raw/l2r74/O6-L2R74-AUDIT.md` — `e2174e8acc09d88f45dbf2a0ef19d6e421fc22cf21d79dd4084726c2292b485b`
- `dgamma-raw/l2r74/proof-index.json` — `bf082fe894d895f4fd8fd2bd15327e1afae6349f4e96adf74edc9b977e2ae2a0`
- `dgamma-raw/l2r74/source-blob-index.tsv` — `f17263b6e82e90ffac858760c05a63ef2b8059c79bc57d5c6e77bfc72df62dbf`
- `dgamma-raw/l2r74/validation.plan.txt` — `fbd089be7c059da50f06300f0eacb55401002e9f52cb8b6b16eaa71a5c2e5265`
- `dgamma-raw/l2r74/validation-index.json` — `369fa932b3b650f2499dc218d75a8f5d4db9d9e9c049e757a7e7c93e2ca7a817`
- `dgamma-raw/l2r74/evidence-summary.json` — `e816bcfb226ba0c673ea1a18073708b6e16a794d0eb43175e27d7d2efc0ed4ed`
- `dgamma-raw/l2r74/final-source-gate.log` — `37181c985fe0b97789e295310bab5ce0bfce656638f311828133bbdbf80f7dd5`
- `dgamma-raw/l2r74/post-validation-gate.log` — `da37777d40c1ec545e115023a9e024f0d044edef42d419aac859786412eaa9d7`
- `dgamma-raw/l2r74/incremental.verify.log` — `02b52700786294d7795baa88d0d10e4cbd86b6bd442355e52c23ac4ad0f812d8`
- `dgamma-raw/l2r74/proof-pins.verify.log` — `71d8f26b126fbbee8cd532feee57ba93cddb5800bd34e733266e432b71943aef`
- `dgamma-raw/l2r74/d-package/dgamma/receipt.json` — `ba7c7fca0e676e1eaa6ab6a0d4519ffde747ba2af12bc35889c994824f206556`
- `dgamma-raw/l2r74/d-01-heavy/result.json` — `164795738df56a6464b2aef15d6c6a3b8e3251c84243c95584fd58802726c141`
- `dgamma-raw/l2r74/A02-PARKED.idr` — `96409997159b5d1dfcf43d5238e35af0b418977bd6a586e8408e3a007833a9df`
- `dgamma-raw/l2r74/A15-EXHAUSTED.idr` — `ca0235b1dc9bf769d81626ddc49a3edf716ced66197617d721beb33d1b684fb9`
- `dgamma-raw/l2r74/B05-EXHAUSTED.idr` — `14678f06afeb778ea5600df08219fbc0a892a150c10efbed4fb1e3318d120864`
- `dgamma-raw/l2r74/C10-PARKED.idr` — `140b92483a19c36a8bfd5c8911899c213d0bec51b551fccbcc8b98fbfaeb408a`

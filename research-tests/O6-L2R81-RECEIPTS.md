# L2R81 — receipt index

Work-relative paths. `proof-index.json` maps every actual proof start to receipt, candidate, raw stdout/stderr, RSS samples and disposition; only passes have guarded commits. `source-blob-index.tsv` maps the 53 checked Git blobs to proof and validation pins. `validation-index.json` pins the affected closure and all 207 package source/TTC pairs.

| Batch | Natives | Jobs cap | Guard GiB | Own Building | Peak RSS (B) | Max sampled live peaks (B) | Last end UTC |
|---|---:|---:|---:|---:|---:|---:|---|
| `d-01-heavy` | 53 | 1 | 48 | 53 | 2,235,826,176 | 2,235,826,176 | `2026-12-15T18:51:32.041472+00:00` |
| `d-package` | 1 | 1 | 18 | 0 | 252,329,984 | 252,329,984 | `2026-12-15T18:47:23.078448+00:00` |

Proof natives serial, guard 48 GiB and per-native cap 150 s. A/B/C used 16/18/19 micros, 21/21/25 starts and 16/18/19 binds. Proof first start `2026-12-15T17:56:13.945098+00:00`; last end `2026-12-15T18:46:40.376751+00:00`; peak 2,309,668,864 B. The serial D began `2026-12-15T18:47:40.026127+00:00`. Heavy admission waits were observed in 17 proof monitors and 0 wait event(s) in the D monitor; no concurrent heavy natives launched by this lane. All credited proof/D checks had sole own Building, exit 0, no Error and fresh TTC. Package separately quiet. Proof + D + package = 121 native starts.

Nonpasses: exit 0 with Error `a06-1, c01-1, c03-1, c12-1, c12-2`; exit 1 diagnostics `a02-1, a02-2, a04-1, a08-1, b02-1, b05-1, b07-1, c05-1, c10-1`. No new exhausted micro; no V, FULL or unchanged dependency rebuild. Before the package receipt appeared an early receipt lookup found no file and launched no native. The sole actual package receipt and its final verification are pinned below.

## Exact evidence pins

- `dgamma-raw/l2r81/START.md` — `37661cc4eb240090b2189bce51518b023ae948e332faebfadbc79302b7806839`
- `dgamma-raw/l2r81/O6-L2R81-AUDIT.md` — `7d8c3caf228b9bdfa2f89f03619d683c1a1f61aa85094a99a0eaaced1793ace6`
- `dgamma-raw/l2r81/proof-index.json` — `15505d8166035dda547d1be7b4174d8f453d97b1e255a255ee1b0b08e1b7f500`
- `dgamma-raw/l2r81/source-blob-index.tsv` — `bedcea6679794dcface7a25f02f2b2a2732bc41d2ee3961bfa6a8eb2f715e94c`
- `dgamma-raw/l2r81/validation.plan.txt` — `8b2750f23422f51afe526347f5384a5629cd2e6b16ba0e7230821d0e5740f1a3`
- `dgamma-raw/l2r81/validation-index.json` — `eccbe88115c2ca1dc69ca5a55ff17ac9141b5a0bf766584125e25783873ea987`
- `dgamma-raw/l2r81/evidence-summary.json` — `591fee43189e653783c8c8976bce6589c4198526b70b9eb065b1e19ee2808530`
- `dgamma-raw/l2r81/final-source-gate.log` — `bd45b17d76bc421de75f966bda6f2cf2f243bfde3788330034654520765b3efb`
- `dgamma-raw/l2r81/post-validation-gate.log` — `5fa8c8acad4f828e63dafe0278b112986716491d1ab2e3b4c15086490736ad37`
- `dgamma-raw/l2r81/incremental.verify.log` — `2f51c76889c44bbcc8934a0975277ad81ed07b4ffc64ae44a5047a3e9dabb551`
- `dgamma-raw/l2r81/current-proof-pins.verify.log` — `39d699d91d3cab70c9ffac1b2c976a9253a893d6ce6e7523401d5ac85bf487da`
- `dgamma-raw/l2r81/d-package/dgamma/receipt.json` — `bdad878b689c5962a052f318ef032fe7b332bffb38749303f767ff5ab42df139`
- `dgamma-raw/l2r81/d-01-heavy/result.json` — `1452864cb52a20079ca29d5836a2b550acfeb37c45616fd78f3e850bd00f38d7`
- `dgamma-raw/l2r81/d-package.monitor.log` — `5d2972634e4142d29958daa0e1c837ab4a295037b67da0aa4b2f0dd79fe6f060`
- `dgamma-raw/l2r81/d-01-heavy.monitor.log` — `778d61d263d6386b70832267692f3028faedee80a441fa1e4d028eda1c138090`

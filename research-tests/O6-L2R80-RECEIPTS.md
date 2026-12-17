# L2R80 — receipt index

Work-relative paths. `proof-index.json` maps every actual proof start to receipt, candidate, raw stdout/stderr and RSS hashes; only passes have guarded commits. `source-blob-index.tsv` maps the 29 Git blobs to proof and validation pins. `validation-index.json` pins the exact closure and the package's 207 source/TTC pairs.

| Batch | Natives | Jobs cap | Guard GiB | Own Building | Peak RSS (B) | Max sampled live peaks (B) | Last end UTC |
|---|---:|---:|---:|---:|---:|---:|---|
| `d-01-heavy` | 29 | 1 | 48 | 29 | 2,229,731,328 | 2,229,731,328 | `2026-12-15T17:47:58.154707+00:00` |
| `d-package` | 1 | 1 | 18 | 0 | 252,329,984 | 252,329,984 | `2026-12-15T17:46:53.224767+00:00` |

Proof natives serial, guard 48 GiB and per-native cap 150 s. A/B/C used 6/15/10 micros, 7/24/13 starts and 6/15/8 binds. First proof start `2026-12-15T17:20:58.711789+00:00`; last end `2026-12-15T17:46:14.376652+00:00`; proof peak 2,191,589,376 B. Credited proof/D natives had sole own Building, exit 0, no Error and fresh TTC. Package separately quiet. The serial D began `2026-12-15T17:47:09.869542+00:00`. Observed heavy admission waits in 7 proof monitors and the D monitor; no concurrent heavy natives launched by this lane. No V, FULL or unchanged dependency rebuild. Proof + D + package = 74 native starts.

Nonpasses: exit 0 with Error `b12-1, b13-2, c03-2, c03-3, c04-1`; exit 1 diagnostics `a04-1, b02-1, b02-2, b04-1, b04-2, b13-1, b15-1, b15-2, c02-1, c03-1`. C03 is the only exhausted micro; C02 is parked after its first authentic rejection. No compilation or credit for any reverted bytes after the last listed attempt.

## Exact evidence pins

- `dgamma-raw/l2r80/entry.md` — `d58328384c78801dfa5cd1424135c63454ceade9dfc4cbd3a0e3480006873dd0`
- `dgamma-raw/l2r80/prior-review-p2.md` — `5387f953a220f5e1913d1eff2cb2d6876b62c0f03672a16e82107a8828975577`
- `dgamma-raw/l2r80/c02-stop.md` — `380a893440fe2cf17ecada27f08cc35ae01f04c3225974d311a54712d0585ab4`
- `dgamma-raw/l2r80/O6-L2R80-AUDIT.md` — `15950a8dcfd39ec55805fd34c06fcda5a7c848e1d834ccb4415ed81f3c77578a`
- `dgamma-raw/l2r80/proof-index.json` — `69bda6a25e9dc47d82f6cad96ca5495e340f32c64d60ff4b55320dcf6dd21950`
- `dgamma-raw/l2r80/source-blob-index.tsv` — `40fb10fc28cd0e9a07e767364cc7a87f789dde2809ea701198ce0f9020e20065`
- `dgamma-raw/l2r80/validation.plan.txt` — `0f10ed45749ba423636e95862b8086a3962cbb1a2666d00471ed168fbc8036ad`
- `dgamma-raw/l2r80/validation-index.json` — `4be3589515fce98144c42141d2f0c8ef4a39ab58f341d393df89c2c9ae08e209`
- `dgamma-raw/l2r80/evidence-summary.json` — `2a81722971f821eb8ea77bf5a07eea0ea66593ffc696cb70c70a3040d796df6a`
- `dgamma-raw/l2r80/final-source-gate.log` — `dba767c74d0bcc5cbf261e2fa5aec0627f6267310bf61421c35d892858c09b5a`
- `dgamma-raw/l2r80/post-validation-gate.log` — `7e62ce397193484fc01ccb6d270b1e53cfe072c2307d3874c3d60bc57336b128`
- `dgamma-raw/l2r80/incremental.verify.log` — `0c8335fa855959c9e67e490782427f3531c95396bff37e76ef8c1afc1a7499d8`
- `dgamma-raw/l2r80/current-proof-pins.verify.log` — `2510492035c43c86ab069c426c638bf795544061271f602d43f4e9dc5b846073`
- `dgamma-raw/l2r80/d-package/dgamma/receipt.json` — `543ff49693f162f68a8aeb2a3ad02caee475818a0e0e9fd732b72e30f6e9e6d6`
- `dgamma-raw/l2r80/d-01-heavy/result.json` — `eec34c3d49fb16133121a40c25491cd555f10d07a0abbc9e81bbd9ee0225906d`
- `dgamma-raw/l2r80/d-package.monitor.log` — `bbda2e760c425b451666c198502e0c6d463ea41564877d80e00043f61f550775`
- `dgamma-raw/l2r80/d-01-heavy.monitor.log` — `d937713a94406baf212504bdc0e4af9de9700f8cd980666de068f1617a5d56d5`

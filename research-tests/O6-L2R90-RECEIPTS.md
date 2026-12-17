# L2R90 — receipt index

Work-relative paths. `proof-index.json` indexes exact candidates, native receipts/logs, sampled RSS and commit disposition. `source-blob-index.tsv` couples the 25 Git blobs to proof and D receipt pins. `validation-index.json` gives the complete D and 207 seed pins.

| Batch | Natives | Jobs cap | Guard GiB | Own Building | Peak RSS (B) | Max live peak sum (B) | First start UTC | Last end UTC |
|---|---:|---:|---:|---:|---:|---:|---|---|
| `proof` | 41 | 1 | 48 | 41 | 2,357,706,752 | 2,357,706,752 | `2026-12-15T22:47:32.992786+00:00` | `2026-12-15T23:13:36.302317+00:00` |
| `d-heavy` | 25 | 1 | 48 | 25 | 2,370,256,896 | 2,370,256,896 | `2026-12-15T23:13:57.372696+00:00` | `2026-12-15T23:14:17.586094+00:00` |
| `d-package` | 1 | 1 | 18 | 0 | 252,329,984 | 252,329,984 | `2026-12-15T23:14:36.693646+00:00` | `2026-12-15T23:14:52.805982+00:00` |

Proof and D natives had 150 s caps at guard 48; the seeded package had a 120 s cap at guard 18. All were serial in this lane. No external native was sampled, signalled or counted. The monitor recorded waits for the machine-wide heavy slot; the intervals above support house timestamp correlation. The first premature check for the D result file was compiler-free and did not launch a package monitor. The one dispatched package was quiet and passed.

## Exact evidence pins

- `dgamma-raw/l2r90/START.md` — `f3d2f6f946dcdc2205034a4660e261c3ca818ca03fca20c8bf40682a0c872f7f`
- `dgamma-raw/l2r90/L2R89-REVIEW.md` — `b38cd4a92bbbbc507512aa3e1c1939c74e058b413a7f42d112c2436a7bab5ef3`
- `dgamma-raw/l2r90/B04-EXHAUSTED.md` — `08c7b33ad83ea46c51ac1d9c7cd74cff551730c42bcb53ed7c88209d2aaef11d`
- `dgamma-raw/l2r90/PROOF-DISPOSITIONS.md` — `dfe4602b57ebf9c682a6f9c42a1436f313590cab7e9a566bea1f2fbb655b0369`
- `dgamma-raw/l2r90/O6-L2R90-AUDIT.md` — `4b8601070290c2323ef190b29a719fcb69dd7e7c67b123b7bd2775216edfba61`
- `dgamma-raw/l2r90/source-head.raw` — `ab03cb544e95f76a40259d3eba3e79f9a9c186faadf841a5732a9bea3927eaa7`
- `dgamma-raw/l2r90/source-ls-files.raw` — `0a45e3721bffac0bd6d80a92b9961bcc69595e9c217bfd4eea5e56c2ab0b5e7e`
- `dgamma-raw/l2r90/source-commits.raw` — `7f01330b01a72b06b5848d37790c28b2e03d0921c1d8706f9bf03aa35e69356e`
- `dgamma-raw/l2r90/source-numstat.raw` — `b1b62c3e32689ad658bfc94e3bc33f197327991a6310518a36b05815b8ae6ef6`
- `dgamma-raw/l2r90/source-status.raw` — `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`
- `dgamma-raw/l2r90/source-blob-index.tsv` — `d6ddfa21d29dfeeffb3aaeb44501222ac267aa2cf5bc7b91be12a17a30162afb`
- `dgamma-raw/l2r90/proof-index.json` — `f1686865f020a78afd8b53c73327f06750c939b2631b84437493555d71718e1c`
- `dgamma-raw/l2r90/proof-pins.after-D.log` — `0d37a45c2feeb213016c5eb93143726538e6c966d269aeadcdcecd26ec0156ae`
- `dgamma-raw/l2r90/validation.plan.txt` — `18ab5a6bcb31318c1e8a82fe2b2f959492492a74750607b16df55c949f149d8c`
- `dgamma-raw/l2r90/validation-changed.raw` — `43ea734fb353acdb5c92445fd8f67c5847850bdaefe7cd676fa5a4f286e7f6de`
- `dgamma-raw/l2r90/validation-index.json` — `893f263464a1f1f0395a78e1c8264d204e5f47ae4672f4f85f6a7569ab3cbe77`
- `dgamma-raw/l2r90/evidence-summary.json` — `e58f83719acff9f895867eefbb57c8de512e74303f9339907f659a6f073ce71a`
- `dgamma-raw/l2r90/final-source-gate.log` — `fec209b85c407106eace9dec6e555809203fbbc1750741fa58cd4c03ea038aad`
- `dgamma-raw/l2r90/post-validation-gate.log` — `225a0aeb9d1173d2c840b9367c9d651c3b4e6e55f1a2608e709c937787eec356`
- `dgamma-raw/l2r90/incremental.verify.log` — `d0f001e9bc41794d120f8312373498185f9575bec467f58cbc51b250e9dad4a0`
- `dgamma-raw/l2r90/d-heavy/result.json` — `ac6303f97d6ce8bb7d5fdc9c488c492de45dc3e220ccbd8b00560e4655a6dcad`
- `dgamma-raw/l2r90/d-heavy.monitor.log` — `1f58a87c840996eb4f69a70e7661a88d400ab4622cb00745c8393ead0605104f`
- `dgamma-raw/l2r90/d-package/result.json` — `297f2d33c1de7423870df63e47006c05bf2cb78b92e4aedb72afd28a6799cd9d`
- `dgamma-raw/l2r90/d-package.monitor.log` — `24fc210be0a048992d69af3bc27bfd17af5a4488938a339af3cb5f0185305fb4`
- `dgamma-raw/l2r90/d-package/dgamma/receipt.json` — `d597ae3eb97509df03486a524da09e3bc414622102c0dac79cc55283d826da32`

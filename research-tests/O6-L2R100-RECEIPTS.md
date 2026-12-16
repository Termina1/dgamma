# L2R100 — receipt index

Work-relative paths. `proof-index.json` indexes all exact attempted candidates, failures, stream/receipt pins and guarded commits. `source-blob-index.tsv` couples the 31 committed source blobs to their proof and validation receipts. `validation-index.json` carries all D pins and all 207 package seed pairs.

| Batch | Natives | Jobs cap | Guard GiB | Own Building | Peak RSS (B) | Recorded lane `livePeakSum` (B) | First start UTC | Last end UTC |
|---|---:|---:|---|---:|---:|---:|---|---|
| `proof` | 47 | 1 | 18 / 48 | 44 | 1,478,279,168 | 1,478,279,168 | `2026-12-16T02:58:58.274344+00:00` | `2026-12-16T03:38:54.031296+00:00` |
| `d-light` | 24 | 1 | 18 | 24 | 1,346,355,200 | 1,346,355,200 | `2026-12-16T03:39:48.801285+00:00` | `2026-12-16T03:40:06.224916+00:00` |
| `d-heavy` | 7 | 1 | 48 | 7 | 1,478,262,784 | 1,478,262,784 | `2026-12-16T03:40:14.286935+00:00` | `2026-12-16T03:42:42.001357+00:00` |
| `d-package` | 1 | 1 | 18 | 0 | 252,313,600 | 252,313,600 | `2026-12-16T03:42:49.950520+00:00` | `2026-12-16T03:43:07.177852+00:00` |

All batches serial. Caps: 60 s light; 150 s declared-heavy; 120 s seeded package. Recorded cross-lane heavy waits appear in the raw monitor logs. All successful non-package invocations have one own Building, no Error, exit 0 and a fresh TTC; all original PASS proof pins are still valid after D. C05 timeouts contributed no Building or proof credit. The seeded package streams are empty.

## Proof rejects (retained; not refutations)

- `A02-1` (exit 1): stored Remove projection through opaque helper did not convert. `dgamma-raw/l2r100/A02-1/L2R100ReadPacketTape/receipt.json` — `0de808981a66003d6077e553ab3e0e8f5b8e6c5c82ee74ab7a6380d23d4565e6`.
- `B02-1` (exit 1): local binder did not refine observed tag. `dgamma-raw/l2r100/B02-1/L2R100DecSuffixRequest/receipt.json` — `4bcc0abd1cc1e997b44a36630a99c0f3e5f7aa40c0b17caf32d572fe0c937b4c`.
- `B06-1` (exit 1): missing direct Coeffects. `dgamma-raw/l2r100/B06-1/L2R100ReplayNativeSuffix/receipt.json` — `cfb56607f59343924e13df34520e1d0325294ffd1ba206126caf4d9a80c08dde`.
- `B06-2` (exit 1): erased pair pattern. `dgamma-raw/l2r100/B06-2/L2R100ReplayNativeSuffix/receipt.json` — `5b7774fe1c640e723b9ec9a67356c37977abf9e436aa302a08c2009b99f21284`.
- `B06-3` (exit 1): dependent interleaved recursion not covering. `dgamma-raw/l2r100/B06-3/L2R100ReplayNativeSuffix/receipt.json` — `f2a814a7be18c5da7678bc2b3984cda1249a25a34c2ff568c1819cb3817164f9`.
- `B09-1` (exit 1): erased before index inaccessible to runtime transition projection. `dgamma-raw/l2r100/B09-1/L2R100ReadOriginalSuffixGrammar/receipt.json` — `6c8b09e000a10a4c8c78670354862046a0aeae0bba54423058978e6c3a395015`.
- `C01-1` (exit 1): captured dependent Root constructor cases not covering. `dgamma-raw/l2r100/C01-1/L2R100FivePacketInternal/receipt.json` — `ede7b7ac4a67b69a82e1a3131b67b5fc91fc7729dd2523b89e086a08d25e99a0`.
- `C01-2` (exit 1): same coverage diagnostic after explicit child label. `dgamma-raw/l2r100/C01-2/L2R100FivePacketInternal/receipt.json` — `d9ab6969908687f927254002f62133488f784aab2eb85f9f366152088d84b093`.
- `C02-1` (exit 1): two separate inline case motives did not convert. `dgamma-raw/l2r100/C02-1/L2R100RecognizedControlLabel/receipt.json` — `a2060c88fcfd04abb5a1777f99efde77eb61e351a9792a021078a096f046c4c3`.
- `C02-2` (exit 1): nested action form would not refine `transitionAction` in LHS. `dgamma-raw/l2r100/C02-2/L2R100RecognizedControlLabel/receipt.json` — `5daa1c4e48954b38fb6de7aaada809c73c0675452e878ac3b900e711a7789b9d`.
- `C05-1` (exit -9): 150 s timer on direct enriched reader. `dgamma-raw/l2r100/C05-1/L2R100ReadExternalPacketTape/receipt.json` — `ae88b299863bca64093d15cc0318987d958fa3a7e121a8e98f4ef65ec1a5892e`.
- `C05-2` (exit -9): 150 s timer with explicit endpoints. `dgamma-raw/l2r100/C05-2/L2R100ReadExternalPacketTape/receipt.json` — `9555723efdd67c27225d79c5d964fd8024aa46e188e2c5108a74286ad8b3b4d6`.
- `C05-3` (exit -9): 150 s timer despite explicit-cell packer factoring. `dgamma-raw/l2r100/C05-3/L2R100ReadExternalPacketTape/receipt.json` — `49f7ac1f7776a1443f64b3abaf2f8eff934791ea35ba5ec802c7e7e979cd404b`.
- `C06-1` (exit 1): missing direct CP3 transitionCount. `dgamma-raw/l2r100/C06-1/L2R100PackNativeReadbacks/receipt.json` — `5193d64ed06eacec23a57021c8a1b4e8327fd23c3329c43d31dacefa387dcaf5`.
- `C16-1` (exit 0): exit 0 with Error, missing direct Decidable.Equality. `dgamma-raw/l2r100/C16-1/L2R100ReachedWholeTape/receipt.json` — `b2c9bab60f9c42023c6e5dcf6d006192977b7eb3f87634ab523a68bea180eaad`.
- `C16-2` (exit 0): exit 0 with Error, missing direct packetEdgeDictionaries. `dgamma-raw/l2r100/C16-2/L2R100ReachedWholeTape/receipt.json` — `db60762ad7a82e851570caab987f9c973a0702f498ea0ebcdff32e76d92519ad`.

## Exact evidence pins

- `dgamma-raw/l2r100/START.md` — `71fcb8a86821e442be93a7656b20eb753b2629c4633a56ce625633947ff69104`
- `dgamma-raw/l2r100/PRIOR-REVIEW.md` — `2b08a6cced443fe40d6aedb753c0d13f61852de2c8e0e355a7de02b2383ea6e5`
- `dgamma-raw/l2r100/AUTHORIZATION.md` — `72d8243178da4d93ff125d62f52f052c51c6cf5e4edfe831fc67346eb49f2f79`
- `dgamma-raw/l2r100/B06-EXHAUSTED.md` — `b48f5d597411718881b653dd04b54fb1fb2b6fa339273b5433763f36b5a2aaed`
- `dgamma-raw/l2r100/C05-EXHAUSTED.md` — `76ef6274bee52fa81b09bc3d140c157df38a1ee70bc896390cb56b3ba924faae`
- `dgamma-raw/l2r100/O6-L2R100-AUDIT.md` — `5ea1195ba8a46a2e2d083e6381609148d8d4ea7159f0f3da9de335a26c314712`
- `dgamma-raw/l2r100/range-summary.json` — `80c104eb9f9becfd95742a425f79100384f504c119aeaece628d80d426201a18`
- `dgamma-raw/l2r100/source-closure-review.txt` — `299afdda6523f30a3f42208ae63279abe4c7eb119d518b1a699cae7541a94461`
- `dgamma-raw/l2r100/source-blob-index.tsv` — `7f05b0f70fb67d6b0354224b32c893f0305c939f5625aaf122f38876da156b61`
- `dgamma-raw/l2r100/proof-index.json` — `ba1b82ab9dfbb55eb88946b5697a88c14190f1fc4368e4267188653dbdb179af`
- `dgamma-raw/l2r100/proof-pins.after-D.log` — `1cca62149acb95c805abdc51b7689829bbabeedaf891601ca5989745e4b1d7f1`
- `dgamma-raw/l2r100/validation.plan.txt` — `84c4ddb6884435aa66ab0f145022a48726c7f02b590c9d5a790f8e90fc9bce2d`
- `dgamma-raw/l2r100/validation-groups.json` — `53500626e5bb4376af6398cfafed0ce76e91a988ab8fd6c6f2334271113c2437`
- `dgamma-raw/l2r100/validation-index.json` — `8867885cbdb7cd3b467341c5ac87f47b4ed9baf3c397fd842d6f4ebe33b7eaed`
- `dgamma-raw/l2r100/final-source-gate.log` — `72218d06892960287cb9175f05d0d0b1aa4f50ad39ee7c9eeb765123be498f9c`
- `dgamma-raw/l2r100/post-validation-gate.log` — `133cc3afbfb2f1b37fd5b24c19179877785fc8e9996aef05380b69278aef9099`
- `dgamma-raw/l2r100/incremental.verify.log` — `a116bb8345ecef8665d7176f5b7b2628bd43d43c586bde30c39db6d837bdf639`
- `dgamma-raw/l2r100/d-light/result.json` — `d20d16bbfe7301d35a62e172e4ed5472b2a915923e1b7c746dfd17d4f663ea27`
- `dgamma-raw/l2r100/d-light.monitor.log` — `d9c3dcfbef95d28b1b743ac282bca69c7a4ec7e8ebb904b47f4172bd85796a56`
- `dgamma-raw/l2r100/d-heavy/result.json` — `fa2fe52f43a2919d1ef94fb11a5020e7665a9a07cd6187ed79ac35a5d08c86c0`
- `dgamma-raw/l2r100/d-heavy.monitor.log` — `9e34770a5ec81dca13b02b4afb3accf27091bbe9b701318a6a128e6891e01255`
- `dgamma-raw/l2r100/d-package/result.json` — `620e81b7b4207e85374aab1bd31085ec6198d1e66e0c6f6bacccc76e1fcc442a`
- `dgamma-raw/l2r100/d-package.monitor.log` — `0d0dc7000cd5a10363fbf92097c0c4a6e187279d6b62af466d293d58e3d719c1`

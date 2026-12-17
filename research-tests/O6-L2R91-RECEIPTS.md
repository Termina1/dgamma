# L2R91 — receipt index

Work-relative paths. `proof-index.json` indexes exact candidates, native receipts/log hashes, sampled RSS and commit disposition. `source-blob-index.tsv` couples the 25 Git blobs to proof and D receipts; `validation-index.json` includes all 207 package seed pins.

| Batch | Natives | Jobs cap | Guard GiB | Own Building | Peak RSS (B) | Max live peak sum (B) | First start UTC | Last end UTC |
|---|---:|---:|---|---:|---:|---:|---|---|
| `proof` | 41 | 1 | 18 / 48 | 41 | 2,344,173,568 | 2,344,173,568 | `2026-12-15T23:21:20.135594+00:00` | `2026-12-15T23:50:24.602422+00:00` |
| `d-light` | 12 | 4 | 18 | 12 | 250,150,912 | 777,011,200 | `2026-12-15T23:50:50.357727+00:00` | `2026-12-15T23:50:52.914327+00:00` |
| `d-heavy` | 13 | 1 | 48 | 13 | 2,385,199,104 | 2,385,199,104 | `2026-12-15T23:51:01.374300+00:00` | `2026-12-15T23:51:10.242195+00:00` |
| `d-package` | 1 | 1 | 18 | 0 | 252,329,984 | 252,329,984 | `2026-12-15T23:51:16.523881+00:00` | `2026-12-15T23:51:33.456094+00:00` |

Light proof and D natives had 60 s caps; the declared-heavy ones had 150 s caps. The separate seeded package had a 120 s cap. Proof natives were serial. The light D batch ran first, then the heavy D batch in plan order, then the package. External-heavy queue waits were recorded by the monitor; no external native was sampled, signalled or counted. Two compiler-free metadata assertions (receipt-kind selection and mount alias matching) were corrected without re-running any native.

## Exact evidence pins

- `dgamma-raw/l2r91/OPENING.md` — `970578b8f4a51d28e267bdeb5499c2e43947f7fd23fb7ab74b4736f89203cca3`
- `dgamma-raw/l2r91/B04-EXHAUSTED.md` — `8a98987669bf98a9a1c614fcb916df57ee39874ada91a509ca59703fbf79c761`
- `dgamma-raw/l2r91/B19-EXHAUSTED.md` — `ea6e951912d9a8b719edc19b02a9a9d3fde0dc3f46d381d18f9a6a091b8359ed`
- `dgamma-raw/l2r91/B19prime-authority.md` — `77ecea10dcf1dc39774617041cb4e11c3104b0fbe9e3bec69e75546c18fc0f58`
- `dgamma-raw/l2r91/O6-L2R91-AUDIT.md` — `dfa6cd7a9dfc9f26e315346da2bf7cd718be3e2a3883dbf12c13b47fc31e9784`
- `dgamma-raw/l2r91/source-head.raw` — `00e9e2284f376d12fdf2ffe655eb6eb83126a37d2db0c217988b76ae0610782d`
- `dgamma-raw/l2r91/source-ls-files.raw` — `26e09d4e26ffeeb854fbc2a9aa6d5bdec96b336b6d6da6f57392ca2b1f943a3a`
- `dgamma-raw/l2r91/source-commits.raw` — `55d508a0f184d99843f8f823d0c89cf5d68ada3bd29ef6c570b07ae162e4367a`
- `dgamma-raw/l2r91/source-numstat.raw` — `4f0ad147ebd6be428fc97406f145da7b78f73db6bba4f6fe796fdfb4280e41ee`
- `dgamma-raw/l2r91/source-status.raw` — `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`
- `dgamma-raw/l2r91/source-blob-index.tsv` — `647756f0cec58d24c99237544e2ba51a331bc3967182e3babd8da9049f6bc01f`
- `dgamma-raw/l2r91/proof-index.json` — `10c47da8587bc891720d365ca42cada42a57b21ce52b7a04e969623bb44cbd30`
- `dgamma-raw/l2r91/proof-pins.after-D.log` — `cd6089fe5d704bc0103ef8904ec8fb06b29cd42ea985d79488634a7c3c707104`
- `dgamma-raw/l2r91/validation.plan.txt` — `be7e52993569cb5ad634048fb176b23fc8725493fa4db2d6363123628b79bd30`
- `dgamma-raw/l2r91/validation-light.txt` — `d667104581526a59461b1e63574d07a170c6cd790c8a851ccca5037c0c2f812f`
- `dgamma-raw/l2r91/validation-heavy.txt` — `188c17fdc3403ddb95fa208dd1a45fe3c72d7a326810d365ba54b5067505a37f`
- `dgamma-raw/l2r91/validation-index.json` — `b36c9659d15b320164d00a3a96cfd2432ae46eb86871d4a3e083c3f20b3cfb84`
- `dgamma-raw/l2r91/evidence-summary.json` — `fb02b48aaed2faf0870ca2f65a44719608550f7b9d51154a0cd8d7a1dd25c6a1`
- `dgamma-raw/l2r91/final-source-gate.log` — `e8a6829db5ab8af29540d883281d5f1613c9b7c036c6ae9b26e99b33afb3a6e9`
- `dgamma-raw/l2r91/post-validation-gate.log` — `6a6f2c51559382d89f224486dc91447940f5de8d68de55383be8d00e2580877f`
- `dgamma-raw/l2r91/incremental.verify.log` — `c716307c1672fd00f858b625904969cdb63af2f602686831520ab21ee66f669c`
- `dgamma-raw/l2r91/d-light/result.json` — `90bfdeb84f6ffcf95ddaa7d2d8f4245f348af8faf1bf91dc801420512acf844e`
- `dgamma-raw/l2r91/d-light.monitor.log` — `7952abb634d0c0aa16f8a50b527daa871f5b16473d9b30e31ad042ec3220c2e6`
- `dgamma-raw/l2r91/d-heavy/result.json` — `88c44dc00a0a183f21963c245aa5a58f6b854739f461bd72160304ff7e61794a`
- `dgamma-raw/l2r91/d-heavy.monitor.log` — `1bee2ff6bd468463e40e1f6f35ad2da03570ee03e9a8e0f312f59aae55825895`
- `dgamma-raw/l2r91/d-package/result.json` — `61f8fdd310c37acaca6d0e50c70dfd2e9309c6d41bd4549f7d8b086694358531`
- `dgamma-raw/l2r91/d-package.monitor.log` — `7644224bd4e954d8e89d42501b1bb8ac3894043fccc0ad627b73a0145d830f16`
- `dgamma-raw/l2r91/d-package/dgamma/receipt.json` — `dbf469bf756e834d0c47007cd83470ca70a945abb30a04535c9cccda426e526e`

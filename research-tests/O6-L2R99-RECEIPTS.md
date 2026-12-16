# L2R99 — receipt index

Work-relative paths. `proof-index.json` indexes exact candidates and bind, source/TTC and log pins. `source-blob-index.tsv` couples all seven committed blobs to their proof and validation receipts. `validation-index.json` contains exact D and the 207 seed pairs.

| Batch | Natives | Jobs cap | Guard GiB | Own Building | Peak RSS (B) | Recorded monitor `livePeakSum` (B) | First start UTC | Last end UTC |
|---|---:|---:|---|---:|---:|---:|---|---|
| `proof` | 8 | 1 | 18 / 48 | 8 | 1,418,608,640 | 1,418,608,640 | `2026-12-16T02:35:00.953440+00:00` | `2026-12-16T02:43:52.056846+00:00` |
| `d-light` | 5 | 1 | 18 | 5 | 297,156,608 | 297,156,608 | `2026-12-16T02:45:31.998643+00:00` | `2026-12-16T02:45:34.598157+00:00` |
| `d-heavy` | 2 | 1 | 48 | 2 | 1,416,691,712 | 1,416,691,712 | `2026-12-16T02:51:40.981542+00:00` | `2026-12-16T02:51:43.163187+00:00` |
| `d-package` | 1 | 1 | 18 | 0 | 252,329,984 | 252,329,984 | `2026-12-16T02:52:43.237818+00:00` | `2026-12-16T02:52:59.450442+00:00` |

All batches serial. Caps: 60 s light; 150 s declared-heavy; 120 s seeded package. The recorded `livePeakSum` is the stored monitor field, not a separately measured concurrent maximum. The proof and D-heavy logs record waits before their native starts; neither validation nor a proof rebuilt any dependency. Each successful non-package receipt has exactly one own Building line and no Error. The seeded package had both streams empty.

## Proof reject (retained; not a refutation)

- `C01-1` / exit 1: missing direct `L2R93NextPacketSlot` import when reducing the forwarded slot index. Direct import only repaired `C01-2`. `dgamma-raw/l2r99/C01-1/L2R99ScreenedNativeRelocation/receipt.json` — `d1989e6b6fdf70c4e721270c2afbaab27643b6a0fc2dbd3e20723554ebfe00c3`.

## Exact evidence pins

- `dgamma-raw/l2r99/PRIOR-VERDICT.md` — `02c740a5bbd212a49f5e61dad2d09ab2f25fcadd6c66985f3c395fc11d44eee9`
- `dgamma-raw/l2r99/B-AUTHORIZATION.md` — `478eb9e96ea27c1b4dc503d706381b83da17e9e9b5a2d842437f99317f302d4f`
- `dgamma-raw/l2r99/O6-L2R99-AUDIT.md` — `a5d6ec4918c164c39be77359e464137098363939ae338d49a8d2072b542fb291`
- `dgamma-raw/l2r99/range-summary.json` — `7032c0868af9530ec861ddd777e6d74717dceee317646f51a381e645a99d8371`
- `dgamma-raw/l2r99/source-closure-review.txt` — `fc09cb07f8565018009bbd4a314bbd90fa438c80d3b5da62555b624964a33b7e`
- `dgamma-raw/l2r99/source-blob-index.tsv` — `a5082654856a368b58bdbeb38e957d5fa12a35c1cb1654fc1355667fabc98bbf`
- `dgamma-raw/l2r99/proof-index.json` — `c1a4fc9fd7cd4da94d6f7346542bfcabe784ed5b28b339de5bacaed8b3f5f828`
- `dgamma-raw/l2r99/proof-pins.after-D.log` — `e9de9445775bcc51b9b06fe10a11b7fd6c214816fc7e8cfa10df5d5817d201d3`
- `dgamma-raw/l2r99/validation.plan.txt` — `ccfc054928a75eb3328d03975804d8932866789303ad40aef2b22960c6be9013`
- `dgamma-raw/l2r99/validation-groups.json` — `675e156c364c9456f099610b1b6f55ce91f7be94657eb2b1bfdc9ae6f178f3f2`
- `dgamma-raw/l2r99/validation-index.json` — `a61fe4f89eabcbef760c965e9082d28afd7b903ddd762859eb18179fff123dc9`
- `dgamma-raw/l2r99/final-source-gate.log` — `ab9db1475282271dfaa1f8b409ac0ca4ea2e87b8d597ce303c88e5bd9639aab6`
- `dgamma-raw/l2r99/post-validation-gate.log` — `d9be87035cb1e2c2a8d9fb139ad3bc9f718bbdcd5e6f2247882a12d30f2823ea`
- `dgamma-raw/l2r99/incremental.verify.log` — `14e225362548d38dbdedd819872ead157a758194f07db47e1d2b59e03c5bba5c`
- `dgamma-raw/l2r99/d-light/result.json` — `4d93e84cc1a9f0a3c79c717de1c52cdd0eb81a0f611ea9aab71be51ce2019104`
- `dgamma-raw/l2r99/d-light.monitor.log` — `2d594c8afc198267a29e99c6931e2a5ead89941a17b921dfd917a52c22f497bf`
- `dgamma-raw/l2r99/d-heavy/result.json` — `ad22e2c0021e5d478ea055c6a735008b12706f50256fd0d315ec8a371e1aafe4`
- `dgamma-raw/l2r99/d-heavy.monitor.log` — `7b9c93102df50fa957d4902467da11703452144bf96b723220d749113eeb1ec5`
- `dgamma-raw/l2r99/d-package/result.json` — `69be1972231ff7fb5bf6569dc181b5853ae81ff01db33d185dd13b2adfa7e084`
- `dgamma-raw/l2r99/d-package.monitor.log` — `308eb812a6ecdfc011b1b5445e417edc79d328ddcd3a99171bf9db673366cc68`

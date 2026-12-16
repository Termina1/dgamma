# L2R73 — receipt index

Work-relative paths. `proof-index.json` indexes all 32 real proof starts with outcomes/log hashes, 23 source binds, seven rejects, and two superseded nonbinding passes. `source-blob-index.tsv` maps exact commit, blob, source/TTC pins, proof and D receipt to each path. `validation-index.json` pins the exact closure and the 207 package seeds. No credit for failures or unbound trials.

| Batch | Natives | Jobs cap | Guard GiB | Own Building | Peak RSS (B) | Max sampled live peaks (B) | Last end UTC |
|---|---:|---:|---:|---:|---:|---:|---|
| `d-package` | 1 | 1 | 18 | 0 | 252,329,984 | 252,329,984 | `2026-12-15T13:13:11.962691+00:00` |
| `d-01-heavy` | 23 | 1 | 48 | 23 | 1,721,647,104 | 1,721,647,104 | `2026-12-15T13:13:59.922588+00:00` |

Proof natives were serial at declared 48 GiB (peak 1,726,595,072 B). Each credited native had one own `Building`, exit 0, no `Error` and a fresh TTC; after D, the proof pins were independently rechecked and all 23 proof/D source/TTC SHA-256 pairs agree. Only normal monitor wait admission (no cross-lane lock/signalling). The seven rejects were actual compiler diagnostics. The one C08′ receipt is separate from all three C08 attempts. No V, timeout, RSS stop, unchanged dependency rebuild or FULL.

## Exact evidence pins

- `dgamma-raw/l2r73/START.md` — `7b3ef151c7a22bf7d640240c81bee5ae4d7a49ea3bf18cc9810f975db10c383d`
- `dgamma-raw/l2r73/proof-index.json` — `56403ba3e5afd73c838297211458675410b121358583d9f5c91ebc59074442f9`
- `dgamma-raw/l2r73/source-blob-index.tsv` — `7b640e6b5b06f12e54b51a9ab1776702f1c2cbe6db1805f4365826d0680e6a48`
- `dgamma-raw/l2r73/final-source-gate.log` — `92f9c7bfd2db0409fbeec36f81ad3caba67f5d0110d3dd5feb3b0ce6682a6991`
- `dgamma-raw/l2r73/validation.plan.txt` — `0f96e9b98cb240b342af203c25d0f7ad8fee96f31a83ce4c74c0970026d643bb`
- `dgamma-raw/l2r73/validation-index.json` — `0b3d00a6337a7b51ae47bfd6855d64d1777fe2ae1572b37285691864a8864591`
- `dgamma-raw/l2r73/evidence-summary.json` — `432e65bb6f93d4d1c4691fd30b70ab08fca11f7fbca86393c1fc6f96a74e7778`
- `dgamma-raw/l2r73/proof-pins.verify.log` — `05896c5ca64728f4d804e2873d2d92eb2a815095ae7d12eb537c9898ad0cc26f`
- `dgamma-raw/l2r73/incremental.verify.log` — `5a2dd6bad926b45f9d52566157aab1620d4161833a83580f2f9d89a8b1a730d8`
- `dgamma-raw/l2r73/d-package/dgamma/receipt.json` — `d5260b97cab48f791d7cdba7290c617e252396bf9913063e21a98fec5db62e5f`
- `dgamma-raw/l2r73/d-01-heavy/result.json` — `d15150d78e82c97aba9244610ebee6e15f30ebe1ce4feeca5997c92de26c17ca`
- `dgamma-raw/l2r73/C08-STOP.md` — `def33f131d44dc188b906454cbc5ca3bc9e7c03154fd89f9553b9ab6c0dc263b`
- `dgamma-raw/l2r73/C08-prime-approval.md` — `7e7022113fe7826073e87ad7b438be7daecd2419f4bbea29f91d3ade0247b32e`
- `dgamma-raw/l2r73/C08-prime-STOP.md` — `db808721417b6eb9b9f60757355260d55d2033f40202a73c04ec511dc7ab5adf`
- `dgamma-raw/l2r73/c08-prime/L2R73AssessCheckedLaterRoot/receipt.json` — `f3d7c80d8191654e81de44f7acebbf5581a4e901558ff1ea1e373606ee45d935`

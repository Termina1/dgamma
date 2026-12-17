# R264 — proof and incremental receipt index (2026-12-15 UTC)

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/r264/`. Base `e46ba1939da11aae7b1739da942e1e442161f0d5`; source `9855ee5453ec695b23374e5e4d6b9e77570a97fb`, tree `4d78e0cc86e673dccc898cd64331c61a76f9f640`.

- **Proofs:** 43 serial monitor natives; 39 guarded binds (A8/9, B18/21, C13/13). `FINAL-PROOF-INVENTORY.json` pins every attempted candidate and its native receipt, streams and RSS, plus guarded commit and source/TTC pins for passes. First native started 14:00:20.835656; last ended 14:21:38.905374. Peak 9,624,092,672 B. No monitor logged a wait for another heavy monitor.
- **Rejects:** four exit 1, all uncredited; A03-1 needed an explicit dependent pair type, B09-1 needed the direct Coeffects definition, B10-1 needed explicit lookup indices, and B12-1 needed a direct CP3 import. All passed on attempt 2. Two verification commands attempted on failed receipts were refused before Git binding. No third attempt, timeout, RSS stop, dependency rebuild, or cache refresh.
- **Separate package:** 207 original seeds, zero `Building`, peak 1,031,028,736 B, 14:22:12.434056–14:22:29.335989.
- **Incremental D:** 39/39 exact changed and reverse-import closure. D01 (24) light with up to 4 pairwise import-independent validators; then D02 (15) declared-heavy serial. D ran 14:22:53.206459–14:23:55.543649. Each target exited 0 with one own `Building`, no Error, fresh TTC and monitor-restored target date; all source/TTC hashes match the proof binds. Peak 9,624,092,672 B; maximum live peak sum 9,624,092,672 B. No FULL, repeated D, forbidden rebuild, or migration. The final source-tree gate recorded only the historical 3 untracked paths, production/R205 pins, census `[1,2,0,0,0,1,0]`, and no compiler candidates.

```text
bd1e0ab7efcefe4f6109fbfe02c3fc8361fe0b75630fb188f851cd3aba957d25 entry.md
cfd66dab680691c037d85e6c90909536d8ea63219fbb2c9738ab91c9ef0879a6 FINAL-GIT-SOURCE.gate.log
cef50313849fff1326392c07d80036feacea585ad904e5402534885e0241c195 FINAL-PROOF-INVENTORY.json
d8626c698a05fc402a00e4716dc1c0b445d8af54b79ffabb2873b49a5dc0239c FINAL-VALIDATION-INVENTORY.json
aa07eb9d92684b522917ef09cff33fefc151315645d06b5383faf14f5b8413f6 FINAL-D-PLAN.txt
d142ff06c6290e1b774c1d9a055054489b9adfe20c2abecb83e0f31f47f9b78f FINAL-D01-paths.txt
45c4b6ff1697f2abb070d4da4118392b22efe3e128a63b9b90c522e0448124b4 FINAL-D02-paths.txt
e1f2a41de6b03f5e7ec0dcd94cf2a768be0fd0174a6a5c581cff5aed721e860f FINAL-PACKAGE/result.json
4059a0757f2f71610295652679d10f69c4d5daacc02a8cf7a9502897a60e00dc FINAL-PACKAGE/dgamma/receipt.json
f7504a715a899812efddaaa4f3aaab786ec269b27ba7a9b38103a5ab91c82f53 FINAL-D01-18/result.json
25b7cf844224bff9eca6d899f297dc3b3923789ae5fdf6d5425e48e28e080de3 FINAL-D02-48/result.json
329058e84311a99badcc9d3a9c0572db65783651d2017ccbf2843742d2cd70bf FINAL-INCREMENTAL.verify.log
138489a89c355375ccdcdda5e85aac514a6bea6bc69d63cf75e0160dec4634ee A03-1/R264EqualWidthSuffix/receipt.json
9e579e4bc4cc5bea4652f7cf745d7d9d49436eaec237d366d2dd720f5743ea0d B09-1/R264ReadControlHead/receipt.json
d02c454adac8132e8b2573f8cf2565ee01698580d4eba6979c92c0a0ac423cd5 B10-1/R264RegistrationRow/receipt.json
2bbd359d54f6f1a12901f011b1969db2ed20c8acbd2e5c709edfc360115c79f7 B12-1/R264CoreCell/receipt.json
```

```text
INCREMENTAL OK 39 + package/207 e46ba1939da11aae7b1739da942e1e442161f0d5 9855ee5453ec695b23374e5e4d6b9e77570a97fb
```

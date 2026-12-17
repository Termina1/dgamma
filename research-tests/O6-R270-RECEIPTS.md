# R270 — proof and incremental receipt index (2026-12-15 UTC)

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/r270/`; base `d5f2871ab387a965c7f0cbbefe80a5bb595e4ead`, source `046a5f5696a0a034de7ecb4c51b239280a44d18b`, tree `9871c3d00a2b972504b3a41e503dfcb209569f9e`.

- **Proofs:** 42 serial natives, 35 verified source bindings and seven uncredited natives. First start `2026-12-15T19:03:51.686696+00:00`, last end `2026-12-15T19:38:20.818255+00:00`, max peak 9,628,663,808 B. The proof inventory pins native receipts, candidates and source commits.
- **Proof rejections:** A04-1 and B03-1 missing direct imports; C03-1 native joined-state projection did not reduce at a variable cut, C03-2 as-pattern did not expose the literal ribbon constructor to its consumer; C10-1 and C11-1/2 missing direct imports. All corrected inside the three-attempt budget. No exhausted retry, resource stop or incidental dependency rebuild.

| Validation output | Credited / launched | Native interval UTC | Max live peak sum (bytes) |
|---|---:|---|---:|
| `FINAL-PACKAGE` | 207 seeds, zero Building | `2026-12-15T19:38:53.670393+00:00` – `2026-12-15T19:39:10.786254+00:00` | 1,031,012,352 |
| `FINAL-D01-18` | 1/2 | `2026-12-15T19:39:28.167161+00:00` – `2026-12-15T19:39:30.202575+00:00` | 1,067,597,824 |
| `FINAL-D02-48` | 6/6 | `2026-12-15T19:39:30.486115+00:00` – `2026-12-15T19:39:40.368162+00:00` | 4,409,458,688 |
| `FINAL-D02B-48` | 1/1 | `2026-12-15T19:40:42.093387+00:00` – `2026-12-15T19:40:43.257661+00:00` | 1,067,630,592 |
| `FINAL-D03-18` | 4/4 | `2026-12-15T19:40:43.495144+00:00` – `2026-12-15T19:40:52.246623+00:00` | 18,299,027,456 |
| `FINAL-D04-48` | 23/23 | `2026-12-15T19:40:52.571852+00:00` – `2026-12-15T19:42:35.978162+00:00` | 9,628,712,960 |

The monitor-planned closure has 35 new targets and no old reverse dependents. `FINAL-D-GROUPS.json` is the intended grouping; the actual evidence is in `FINAL-VALIDATION-INVENTORY.json`. D01 accidentally included `R270SelectLocalBirth` (declared 48) at guard 18. Its own native pass is kept but **not credited**. Only the guard-48 D02B receipt for that target enters `verify.py --since`; D01 contributes only the `R270LedgerInWindow` receipt. D02 excludes the misplaced target. The two corrected/native groups finish before its downstream D04 checks. No valid D repeated.

Each credited D has one own `Building`, clean logs, exit zero, fresh TTC and restored source mtime. All credited D source/TTC pins match the corresponding proof. Light batches used up to four live import-independent checks; declaration-heavy targets ran serially at their prescribed guard. Package was separate, quiet and seed-only. Two Git gates and static source checks passed. No FULL.

```text
434259b45a5a0e72be210d5efae2d1b902ecb386131008bffcbcdbee9ee95848 entry.txt
d60fdf52fa73750c463cc18b7b325b392633a38500761c328fca4a2703ec275f SOURCE-STATIC.txt
cd4e58567cee25e2c57059c7321aac48ebabead7d52f2a1f3f04c7b4a24c3cc2 FINAL-GIT-SOURCE.gate.log
06cd5b50b5dc6d16de04590df1bbf4636c60bbca035ba83d1e92cedf89441f22 FINAL-GIT-POSTVALIDATION.gate.log
f54c37ac6a84269bf47759625b37244512b46836cfbb06994edaa72f1a42e953 FINAL-D-PLAN.txt
e330fa0e731416b18a2d1d3851152866c245b9dd80619bb41b85da2ed299b60c FINAL-D-GROUPS.json
d496dc891364bb7974efbe650feb79c898d3b45509a140d28c5b1cd8b88c4d8f FINAL-PROOF-INVENTORY.json
56cca7c7b47892e89f2af331c19a7a98e8e71676e9d6abede700ad1cb94bc547 FINAL-VALIDATION-INVENTORY.json
daf8b669b3c442108a5b1952daddd059cb0d60051f0787bdb844e73b0dbb6054 FINAL-PROOF-VERIFY.log
4996977fff0a63508bedfd714a3dda5ae039b1dca4274153957cf8e1e31dae28 FINAL-VERIFY.log
c7685583170967fef9ea8ca3f1df9fcc3ffe670ead49ec5be7b12ef335dd8a26 FINAL-PACKAGE/result.json
4bbc2d11edd2827d7c066013580ebcf0053907873229097b0571819ac3c6cc77 FINAL-D01-18/result.json
7f5b9bc4e1ef5f1dcbbdeb7cd79fb6d1622836f21fb591afd9b93f7f13edd4aa FINAL-D02-48/result.json
ccefd14748363540d5ef27a16ded7c9a9cc2d541b7bd38d8b5032b765b5f728c FINAL-D02B-48/result.json
964ff77628f7e09dfe590bd60f85638b6834390142397e6443f7597ffa9bd8ba FINAL-D03-18/result.json
dba18cdef067da4f00fa22e6fdc3849c9141711aad4fea3d658f666b719f8817 FINAL-D04-48/result.json
```

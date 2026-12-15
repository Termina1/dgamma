# R269 — proof and incremental receipt index (2026-12-15 UTC)

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/r269/`; base `9c8cad26f5f60239680ce35520acf147a1b32c7f`, source `6a5afc6edf2aa23a2dec4ff9f8d1b336ade9d235`, tree `67067076fb73dc5c265a1c394e7599eceead3ece`.

- **Proofs:** 81 serial natives, 67 verified source bindings (2503 lines, A21/B23/C23) and 14 uncredited natives. First start `2026-12-15T17:56:14.434240+00:00`, last end `2026-12-15T18:53:01.093666+00:00`. Max peak 9,626,337,280 B. The proof inventory binds every candidate, receipt and source commit.
- **Rejections:** A06-1 argument type typo; A08-1 indentation, A08-2/A08-3 direct reduction through TRY helpers (EXHAUSTED, full revert); A11-1 and A16-1 direct imports; B01-1 direct import, B03-1 plus association direction, B09-1/2 direct imports, B10-1 plus-successor direction, B22-1 cut-vs-site mismatch; C08-1 explicit registry type arguments, C10-1 direct import. C23-1 was a monitor heavy-slot wait interrupted by tool timeout with no spawn/native logs/receipt, not a proof failure or credit; C23-2 is the only C23 native. No resource stop or cache-refresh retry.

| Validation output | Passing/expected | Native interval UTC | Max live peak sum (bytes) |
|---|---:|---|---:|
| `FINAL-PACKAGE` | 207 seeds, zero Building | `2026-12-15T18:53:33.503834+00:00` – `2026-12-15T18:53:50.447654+00:00` | 1,031,012,352 |
| `FINAL-D01-18` | 8/8 | `2026-12-15T18:54:50.929825+00:00` – `2026-12-15T18:54:55.274591+00:00` | 9,626,370,048 |
| `FINAL-D02-48` | 50/50 | `2026-12-15T18:55:03.181876+00:00` – `2026-12-15T18:57:47.091183+00:00` | 9,624,043,520 |
| `FINAL-D03-18` | 2/2 | `2026-12-15T18:57:56.130094+00:00` – `2026-12-15T18:57:59.024691+00:00` | 4,060,495,872 |
| `FINAL-D04-48` | 7/7 | `2026-12-15T18:58:03.976863+00:00` – `2026-12-15T18:58:45.609812+00:00` | 9,625,468,928 |

The monitor-planned closure has 67 new targets and no old reverse dependents. Each D has one own `Building`, clean logs, exit zero, fresh TTC and restored source mtime. All D source/TTC hashes match the proof bindings. Validation-only light groups use up to four import-independent jobs; heavy groups are serial, never above the per-lane budget. Package is separate and quiet. No repeated D or FULL. Two Git gates and static source check passed.

```text
dceb5b7b4a7d063da89e665cedc5e186fe2d10a698306d3feb844dc3abb02215 START.md
b425a9bfa0a93ce5eb5e8889c984611945acc9b485c4040764f907670ec4a9d0 R268-REVIEW-P2.md
b2757b3a28837ee3e14c419a81ffe535c524a0629daea6eaf03d7409f3f2460f SEAMS.md
4bba7dc6d5532fcc373d7ead22221c5669fe38ddb96c1a6d3cedba5a52bbe067 SCOPE-NOTES.md
5aafca459dd8f3bf425aebc779ac11761cf3bd99b90e91849974e2c5d8dc1b49 SOURCE-STATIC.txt
dfc348f4fd925b45c6e9c0bd7be4d79a91677292508be68e62f27d27deb50624 FINAL-GIT-SOURCE.gate.log
5910116b7ab30d7568ad354011b3d8638fb58c226a14e97e3c677dedcfd1ff6b FINAL-GIT-POSTVALIDATION.gate.log
83775f5eb3a1b75687569163c6df49608da385751ce2d79cb45a81205621aa49 FINAL-D-PLAN.txt
fd1c7a2a4a0b677f25eb5e4c352fde0fd87358d5d3a2549a3c81fa48470fa3f9 FINAL-D-GROUPS.json
8c1d6ae16503011dfc949469c512c59ef3c38d5678dc5e9b9d2001e4477b6135 FINAL-PROOF-INVENTORY.json
23209af5b0832cd96ce1ff7abffff0c065c421b845b30b42310e9617f7ca1764 FINAL-VALIDATION-INVENTORY.json
165a5939021954806f01378f85beb1f26c946e7fbbf7e1c126966138aaf6bb3e FINAL-VERIFY.log
87405db488896ed4ba87a820bdd9207a04b221b1b66d6a226bb8df71f2a93e7a C23-1.monitor.log
787917792f6deff32588ea834a5e9ae06c7ec89dd573e0a98e4bababd1a4b110 FINAL-PACKAGE/result.json
1a434ccded42a4a898b6666bd926cd4b82cd38e8ede5ddcba4006cbc7f93c874 FINAL-D01-18/result.json
fe087873bf552071bcb543649edf064dcaafc0fbe7a0c526c769a610184dc169 FINAL-D02-48/result.json
7cfd2f2c83f6a45ddf385a67c3ffef1d2574380a8b31ae8375e6539c70692a76 FINAL-D03-18/result.json
3f9c2a26755ee55e46a268e8273e866eceab7ec81ae71d30de1184255caf2a88 FINAL-D04-48/result.json
```

# L3R62 — receipt index

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/l3r62/`. Base `d1c8d8939f1654c4c72f4147a7720debfe13a351` → source `f1a3398095d323fddfc1e6727389bb5c5f63b312`. 43 new modules / 1,927 insertions. All natives guard 18 GiB.

| Kind | Starts | First / last UTC | Peak RSS (B) |
|---|---:|---|---:|
| proof | 56 | 2026-12-16T07:03:20.294298+00:00 / 2026-12-16T07:36:54.409072+00:00 | 321,454,080 |
| validation | 43 | 2026-12-16T07:38:01.743335+00:00 / 2026-12-16T07:38:10.614795+00:00 | 321,454,080 |
| seeded | 1 | 2026-12-16T07:38:10.952724+00:00 / 2026-12-16T07:38:28.008119+00:00 | 1,029,292,032 |

D43/43 reached in eight readiness layers; 203 inherited ancestors prechecked. 117 physical overlap pairs, all transitively import-independent; at most 4 live targets, upper bound on the sum of their per-native peaks 1,224,392,704 B (monitor-reported peak sum 910,688,256 B). Proof starts were serial. Separate seeded package/207 was quiet, no file was rebuilt; sorted compact seed-map SHA-256 `807e0a8df53dd4a9d0e1c0d7b576b59d95da8ddb2ab36da54a252789ae83e337` matches L3R61. Package receipt SHA-256 `572075ce5154b23c3466a3ff1a2b17920a805d8163836bdfd4f17123620c4127`.

| Raw artifact | SHA-256 | Scope |
|---|---|---|
| `START.md` | `f0d2e5620a753a319ef61d2d5ac11f0814e426d9154dacb07b8c958983ce7f75` | Prior verdict, verified seal, start/checkpoint/deadline |
| `SOURCE.full-index.diff` | `0d083f1f2ccbea4a3348f015db416f3999f69733970534d2549812cf3f47994b` | Exact review source range |
| `SOURCE-IDENTITY.json` | `10f566ecac558cb1196869270f384058f29e88d6983b7cf86ed91b8b3f554f1e` | All guarded commits, source blobs and TTC pins |
| `PROOF-INDEX.json` | `455ef5155e87825e16b1830bbacc975f10bf244e06d6c6a7a290cb19b5fa9400` | All 56 starts, raw streams and bind logs |
| `VALIDATION-INDEX.json` | `409977930facc1667ad4f6e171abd5b1daf5117d588151ee4b7356a94540a262` | All D and package receipts/pins |
| `D-PLAN.txt` | `e7797aa7b3ac1e35868cc257abadd6e0a551e59c497b68e554cdd542edbc12a1` | Exact change and dependent closure |
| `D-PRECHECK.json` | `f5ff660df5c5b1cfd9a21586fafa5bdc67fd89b0d8bc8686a508dd80cf5b713b` | Source/seed/cache graph and grouping precheck |
| `D-OVERLAPS.json` | `e4706c70fa2e1dddbcd317b22141f957b7044f2c9a7f2a1ed7dabc89538ac345` | Actual overlap intervals and independence |
| `COUNTS.json` | `87fedad71f8da7fea19cc49f94149a60ff551f899fbb2337da542e991ad69977` | Proof/start/RSS/count summaries |
| `NEUTRAL-SUPPORT-PRECHECK.txt` | `bd3567d42a0283220fe16c814aa71ec7f0817fcdef6e11c3183572e2d4925a0f` | Seed availability of neutral/recovery readers before use |
| `SUPPORT-IMPORT-GRAPH.json` | `d90422f89f88fb575cefc7dd3bee33afa46e28eabc369d98cb2cb7167b191ac8` | Textual seed ancestry, no rebuild |
| `TERM-PATH.md` | `32383ecd1c40ea98f8f500052a59ae0910a0e2a1fc8253fee32b9269ad959746` | Source readback, not an elaborated trace |
| `RESIDUAL.md` | `350ef75fec12df1e814797a87a1d2894a44c53641163418f8ed4b810013399e4` | Scope and remaining proof seams |
| `FINAL-VERIFY.log` | `02943b8c64ebef00b3506d28a6f438c762215fb9087e562dab510e6691ae5926` | D43/43 and quiet seeded package/207 |
| `PROOF-PINS-VERIFIED.log` | `472f9ad23e9eeb39d9390ec24e6047490bed22b12353e4c1966fbf4e5fe8a819` | 43 accepted proof pins after D |
| `FINAL-QUIET-GATE.log` | `f6740f5a2b5e67d553be509135bea94ea26a5376adb5481791433c556ff64f5a` | Clean/base, freeze/census, no compiler candidates |

| Selected bind | Target | Proof receipt SHA-256 |
|---|---|---|
| `a04-1` | `CP5L3R62EraseForeign` | `934c7a1546eb7770fba5d16d1cf57cd089576eb4124395c970831f794b2cb7c8` |
| `b07-2` | `CP5L3R62InitialInventory` | `d48ef96e2fad6508097f912836ec24892a922f983333012d443866ca11de39c5` |
| `b11-1` | `CP5L3R62ForeignEraseAt` | `2eb51bbcedc32150723d002904b7996ab8d2c8e3c3661cc0af86d5043620d66e` |
| `c01-3` | `CP5L3R62CloseOwn` | `41d27fc545458856ed6b35518204e2fd14552b94b5d29342c4192589c56dca8c` |
| `c02-1` | `CP5L3R62CloseInventory` | `76b5ed56e0041684470d750f52e6b805365121a0a8f0907637b3d6d4ce777cf7` |
| `c05-1` | `CP5L3R62MatchedInventory` | `261c10eb13d10867d7dff17e9e51e176f6d2ebcc4e60ced8d8a60d9af542a3dd` |
| `c06-1` | `CP5L3R62LandingInventory` | `b80081fcac22ebf3e1b1f4db4fa4d536661a8b4ea3176320eeedfe4317d6d58d` |
| `c14-1` | `CP5L3R62RemoveInventory` | `fc93f21050bd27e29e04ea67e1c72530efbfa884d7962a35214b163d555706f6` |
| `c15-3` | `CP5L3R62ClosePair` | `95668bbcb3b583bd342d4663e7077730df99c928fa6eeb8b3dad24b3afe7b9f1` |
| `c16-1` | `CP5L3R62RecoverClosePair` | `fd5ae70a1340ab82e4fa79c267e53ffdfdb99c800455b39f7ad7861256a5c7c0` |

All 13 rejects have no credit and retained logs: B03-1 unavailable end helper; B07-1 direct Forward import/exit 0 with Error; B12-1 neutral endpoint inference; B17-1 reserved identifier; B22-1 defining OccurrenceEmbedding import; C01-1 dependent coverage and C01-2 implicit family; C03-1 defining Coeffects import; C09-1 dependent effect projection family; C13-1 lookup family and C13-2 under-inferred call during rewrite; C15-1 reserved identifier and C15-2 reversed associativity. No unit exhausted, no interruptions credited.

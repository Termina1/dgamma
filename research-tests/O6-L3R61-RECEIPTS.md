# L3R61 — receipt index

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/l3r61/`. Base `79604ef275ea50213af95d571e1165c8854b9cf4` → source `e4e2f8156ef57e3994549b08318f4ccd2ffbab69`. 64 new modules, 3,046 additions. All natives guard 18 GiB.

| Kind | Starts | First / last UTC | Peak RSS (B) |
|---|---:|---|---:|
| proof | 80 | 2026-12-16T06:15:47.581461+00:00 / 2026-12-16T06:53:29.675658+00:00 | 458,014,720 |
| validation | 64 | 2026-12-16T06:54:06.589896+00:00 / 2026-12-16T06:54:23.102783+00:00 | 452,198,400 |
| package | 1 | 2026-12-16T06:54:32.223324+00:00 / 2026-12-16T06:54:50.173955+00:00 | 1,029,259,264 |

Validation: exact D64/64, 143 inherited ancestors prechecked, eleven ready layers. 167 actual overlap pairs, all transitively import-independent; at most 4 live natives, conservative sum of per-job peaks over live intervals ≤1,214,283,776 B, monitor-reported peak sum ≤968,507,392 B. No heavy/FULL/refresh or unchanged dependency re-elaboration. All proof runs were serial. Separate seeded package: 207, zero `Building`, empty output, each seed pin identical to L3R60. Canonical compact sorted-key seed-map SHA-256 `807e0a8df53dd4a9d0e1c0d7b576b59d95da8ddb2ab36da54a252789ae83e337`.

| Raw artifact | SHA-256 | Scope |
|---|---|---|
| `START.md` | `451239ab935984ca01caed5148a0b4924f21f94d45386038a5052b3e1cbe9d99` | Prior accepted source/seal and publication/start/checkpoint |
| `PRIOR-REVIEW.md` | `cecc1068571648a20c151c93b41497e2b67e28d351f52c6782f7d4ce38b1b752` | Predecessor review availability and P2 status |
| `SOURCE.full-index.diff` | `5bbffc22ff9113b08bc3ba3f61d61828fa535b72210af1311ea2c65118f5b514` | Exact source-only diff |
| `SOURCE-IDENTITY.json` | `f4c528a23a81f84ae089e1eeea2abca281155c0d7012525a61449852225b68d9` | Source SHA, Git blob/TTC and every guarded source bind |
| `PROOF-INDEX.json` | `1eb44212a20f3cfeb8295673b1afc74f4c356b7dc47fa3c7b7466d4b439004b9` | All 80 actual proof starts, stream pins and bind logs |
| `VALIDATION-INDEX.json` | `e0d3cebd6dd2b024041cffea52d11d27695e2a0dc1ae7fc10289703aa2f7628f` | D64 receipts and separate package/207 seeds |
| `D-PLAN.txt` | `d7d1beeb0f105fe9a6a2f3b4d2db2a0b08eb184dd7f70c176208a9f2deb739ae` | Exact changed + transitive-dependent closure |
| `D-PRECHECK.json` | `67c7db968f4ea2aea311c56ac64776db7b9b72abc3510de4e4c7a6ccebefaa76` | Source closure, all cache ancestors, independent layers/disk |
| `D-OVERLAPS.json` | `5d1433b12a7d4bb1b653912115fb86c5df3d73b586daf016c530501984a21594` | Physical D overlaps and checked independence/RSS budget |
| `COUNTS.json` | `a67dbaa07c9288cf76af2766e4f515641fef7b4af2514f488ec0d0c2bd1577a8` | Clock/RSS/count summaries |
| `A-PRECHECK.txt` | `476bb0ba4c483a7c9b1363d38b1a6fcced4481a600544e55545c9eb673df36be` | Initial directly imported seed availability |
| `SUPPORT-PRECHECK.txt` | `25d076255eca5ed22d8a38b412411fada5eb37588c16bd17a956c5ce5f83dac6` | Recovery and outcome defining support cache presence |
| `INVENTORY-PRECHECK.txt` | `aa36d19ba6de7cff138c53517a789ae9a6655c30b27f7dc5b6ab8e369230d2f3` | Physical path/phase support cache presence |
| `TERM-PATH.md` | `ee04b91c44f054bee58eea444d7be893ad06c6ca2cb5e545d1988be96e8cef94` | Source readback; actual physical recovery only |
| `RESIDUAL.md` | `18c3a7692a504967771aeaef5062d8b71aeb342482dbd6d6c1a3b22d691ab71c` | Exact production and original ambient gaps |
| `A21-STOP.md` | `06112b904fd985a980484b8251fded918b4fb4c0c9791429532e6e7c9ae8aa72` | Exhausted original located attachment, fully reverted |
| `B03-PARK.md` | `bb300ca77caec892e203735ccda3a6cc41b3481076f834411e42385e48e032fe` | Parked projection conversion, reverted |
| `C08-STOP.md` | `7a76dc4a89e9463c8b1a65856ea42d4cd1a21b3fd04edf046a65c1a431ae3c29` | Exhausted general native Advance classifier, fully reverted |
| `FINAL-VERIFY.log` | `7df7e75545a857d48bd25b491cca98a2e3b0a17f4eed78c18eadfe8074ca7554` | Verified D64/64 + quiet seeded 207 |
| `PROOF-PINS-VERIFIED.log` | `964fb168bff8fbcbfc250ef2864ee4153a5819a491a607d8daf0be30d4a26538` | All 64 proof pins match after D |
| `FINAL-QUIET-GATE.log` | `8524cdadbd8c5abd2b088664081c5a1452f8a7f1ce3e6cca7fda643a52e43262` | Clean source, unchanged production, freeze and census |

| Selected proof bind | Target | Proof receipt SHA-256 |
|---|---|---|
| `a18-1` | `CP5L3R61GroupActor` | `90b979781642925b99436f8c9f00b7162e072a16fd062611a0c668604ee44402` |
| `a22-1` | `CP5L3R61ReadLandingInside` | `a92271dfdea1fccaeddd4babf9cc76197268f7bda893377c3e36351d93684f63` |
| `b14-1` | `CP5L3R61CancelCapturedBlock` | `cebfc604b666efeaed96b0f5d3eb11484114befef58992c07d394df20239d1a9` |
| `b16-1` | `CP5L3R61TerminalLandingBlock` | `da2956371ae11f317ab891fbc9976ddca08ebdfcc150ece944e1d8bc3679ad5b` |
| `c02-1` | `CP5L3R61FoldPrefixPlan` | `04ce0f44c3194c968f4d3f7309620a19fd898823d5af0cd3885f7b14139d8a6a` |
| `c11-1` | `CP5L3R61AppendNativeCapture` | `d2208a21b2c5cb4ecefd1607b7755213682d05e0ddd081e1bece53d21918c894` |
| `c20-3` | `CP5L3R61PrependReloadingSpan` | `d443e2a7133cf02a21ce93c7f34bc28ba95f1895bdae3ab0c988f6e94faee397` |
| `c23-1` | `CP5L3R61ReadLandingEpisode` | `944a6f09d27a495b89742784181ba50a3d17df882a3eb044147f4be5501e17a3` |
| `c24-1` | `CP5L3R61RecoverLandingEpisode` | `7661466e8862880f7e3e11bb9647873e03c69b1f99f8fa08b12d7847ed2025d7` |
| `c26-1` | `CP5L3R61CloseAfterLandingAtSettledCut` | `ec647eef263f26d0708848a406c03368ea94a290bd8f21c9c2a6abda123f36b2` |

All 16 unsuccessful proof starts have no credit and retained raw streams. A01-1 doc/parameters parse; A13-1 direct stage import; A21-1/2/3 exact proof conversion (exhausted); B02-1 pair eta; B03-1 stuck inline cases (parked); B05-1 defining Unified import; C07-1 implicit physical endpoint; C08-1/2/3 endpoint/alias/removed-name errors (exhausted); C09-1 reserved identifier; C13-1 pattern name collision; C20-1 refined actual edge and C20-2 coverage of dependent head pattern. No interrupt credit. Exit 0 with Error, where present, counts as reject.

Separate `PACKAGE/dgamma/receipt.json` SHA-256 `fa34fdb758eabfb89fea978652b70dd39973e281e55bafef6a91c234d19192ca`. Complete proof/D file pointers and hashes are in the two indexes.

Predecessor review P2 was recorded after the initial proposal without changing proof or validation pins. Raw `P2-R60-ADDENDUM.md` SHA-256 `7f205bb6a0dd31362ed15039869992a26a44fe95ff134d2835f41da1e9d06bad`; previous raw `AUDIT.md` and `RECEIPTS.md` remain intact; updated document proposals are `AUDIT-R2.md` and this `RECEIPTS-R2.md`, with `IMPACT.md` unchanged.

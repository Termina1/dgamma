# L3R58 — receipt index

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/l3r58/`. Base `3d14d6bcb56ba967f297dd87d4e00b691392d1a4` → source `23b26d0a0a5b016e7d0050db1351cd7875fe1c7a`; 21 new modules, 897 source lines.

All natives guard 18 GiB.
proof: 2026-12-16T04:55:22.366864+00:00 to 2026-12-16T05:07:53.430271+00:00, peak 349,356,032 B.
validation: 2026-12-16T05:08:27.470438+00:00 to 2026-12-16T05:08:35.684545+00:00, peak 343,834,624 B.
package: 2026-12-16T05:08:37.427204+00:00 to 2026-12-16T05:08:55.336949+00:00, peak 1,029,292,032 B.

D: 46 pairwise-independent overlaps and at most 4 live natives. Monitor-reported live peak sum 958,578,688 B; conservative sum of per-job peaks over actual live intervals ≤1,200,865,280 B.

| Raw artifact | SHA-256 | Scope |
|---|---|---|
| `START.md` | `206cdcd85202016b40cbdb9bf43be608d931c31eb53b1d88667abb2664a41fe0` | Prior verdict, seal, handoff and shift clock |
| `SOURCE.full-index.diff` | `31172e96af3c05a55fdbc730d6e94cb8d05918d627a67f8af7c6decd57564d0f` | Exact source-only diff |
| `SOURCE-IDENTITY.json` | `356b38ad321caa3fcb72f04fb3de4f703af45662153d0727988b294743129038` | Source SHA-256, Git blob and bind identities |
| `PROOF-INDEX.json` | `59a3c62fd4a8e1fd747cd6aad12f98391f00c50e95ba2967582323c5d3fb4d7b` | All proof starts, rejects and binds |
| `VALIDATION-INDEX.json` | `3b1b6f743eedc12cf55f3657317bcc9306a197fef66b2e215bbc1ae301ea71a4` | D21 and seeded package receipts |
| `D-PLAN.txt` | `639150b37963056bdbc50b8dc2c57ab872ee6660989627c817b80c01862ec91a` | Exact changed + transitive-dependent closure |
| `D-PRECHECK.json` | `b3046119d6d5497152c64bf853d6c99a65edfc5fb6ab0b8cf1465cc1ec8b4927` | Ready layers, dependency cache, hygiene and disk readback |
| `D-OVERLAPS.json` | `153489283c51deef655c9961099e20b0410a8c6a8ad275eed1771e6946638122` | Actual pairwise-import-independent validation intervals |
| `C04-PRECHECK.json` | `c48f529958c7f05dfa9595916159360fe0ecc5175a7b5d121befaace6980f31a` | R48 Active peer closure/predecessor precheck including the inherited support seed |
| `COUNTS.json` | `abf41fd89d9f933add01123d8b6a999e26bbb9de94ec04a81bdff21bac91b61a` | Clock/RSS/overlap summary |
| `TERM-PATH.md` | `4f4ff53e21b5fb4bdaf7fa346bf214cc9028238db5bc0a6f8f2a5edb774506b4` | Manual source-to-term provenance and protected-call readback |
| `RESIDUAL.md` | `f28f92e7081b30bae317c943c0b3683f5321144b95100e48326b3633a02df146` | Exact limits and next scoped consumer |
| `FINAL-VERIFY.log` | `7a1991f7f7c6f36402c6dd3366a2aa5c0171f5a132af84221f7d4dfceb86cd33` | Incremental D21 + quiet seeded package/207 |
| `PROOF-PINS-VERIFIED.log` | `c9279e4cc931885b6c0c7361453d7035beec9027374421a0b4526d72c85edcea` | All 21 proof pins still match after D |
| `FINAL-QUIET-GATE.log` | `1241f7959d0624062d48ca9a44f3f97cecdc9bcd9b720db41fc8b3b8efe9de6c` | Clean source, unchanged production/freeze/census after own native completion |

| Attempt | Target | Proof receipt SHA-256 |
|---|---|---|
| `a01-1` | `CP5L3R58FirstExchangeNoDemand` | `b0298a16433f6101497b65880e6bbe28bd26d6bd666685127923ed8b8b69fb50` |
| `a02-1` | `CP5L3R58EmptyCapabilityAgreement` | `c47e1e76534dc53dae59ae67e36d5bdbc9470f382ea53b35b941e070abfea5d1` |
| `a03-1` | `CP5L3R58IsolatedInput` | `9731e897bb0ec5c85b492e957614c3640e3abb2337c11db59354848120ac5c00` |
| `a04-1` | `CP5L3R58InstalledImageReads` | `086c9783e1e12dff0b5d13c5d5090a8dec2fbc9c5697573519f574195aedb461` |
| `a05-1` (reject) | `CP5L3R58CompareForwardImages` | `e2e39a883fc06a1f91b22f88b986dd61be459bca7350c3760cb0a9308d0c62f1` |
| `a05-2` (reject) | `CP5L3R58CompareForwardImages` | `5025b251ef6b64bb6d77a2afa2fc27c218f3b9ada0272add96e4b21999e8f1c6` |
| `a05-3` | `CP5L3R58CompareForwardImages` | `4e4c2d02f92b0faa153adaa4c368b918226f0c3015df246cea354bce401d0bbf` |
| `a06-1` | `CP5L3R58MatchedForward` | `31858ee87fd04747fc232287547349e1f0dc54809f21b388b605565df93f76d7` |
| `a07-1` | `CP5L3R58IsolatedOutcome` | `a12dcdb08b77fadbb2b007ae9bc649c843797090fc6dffcb51afaa2f05ec0827` |
| `a08-1` (reject) | `CP5L3R58MatchedInverse` | `97f6c622a73e97acb454de50612ed6d1e5c73f24c207ad854644bccd8ceb72fd` |
| `a08-2` | `CP5L3R58MatchedInverse` | `f3a8f7f3b0c0cf64f04ad816b3515c5a160bc1bde342e4074217a9eb0745df5a` |
| `a09-1` | `CP5L3R58AtMatchedOffsetForward` | `7bbce6df92fbcc2542f4a29820848cae3d355c5aa527cc7ba67e439bdfdc5ccb` |
| `b01-1` | `CP5L3R58AdvanceSplit` | `dd6ffb49835a34157a85758c32fd33be5f6dba36e3748f170e42fe7d2273d32b` |
| `b02-1` | `CP5L3R58SpineReady` | `054ec79a2b10212d25c19bfc553ee94e2ab86ad2d5b43030c692f5fecc35ab43` |
| `b03-1` | `CP5L3R58SplitHeadOccurs` | `7576495b8e3627e02b0058ccab9e317aa15915666ce3146662b00b6088ae9539` |
| `b04-1` | `CP5L3R58ReadNextSpine` | `cf2c06d804f78324207d70ff121659cfc5c18048346239ed2ce0fb2eee69fe77` |
| `b05-1` | `CP5L3R58ReadyLocated` | `d88b1533c575a40dd9e577b3bcde398277274b69747a27cd0ac964341d96b653` |
| `b06-1` | `CP5L3R58LastOpeningSplit` | `1610ccb806068f5347ef118a69c55aba92cc8f29f4cdc52dfa4b74d82977426d` |
| `b07-1` | `CP5L3R58EmptyFinishProjection` | `258c71a3a352872fb6c37d8a9765ce6960421b7d89005e4d1ddefe892dea8a97` |
| `b08-1` | `CP5L3R58EndSpineOwn` | `4656db9d962e3000ba1e7928bd6b3417671ca7f2b60e1248833e291a36c852ec` |
| `c01-1` | `CP5L3R58PushMatchedInverses` | `5dbe78bf853935860db3472438ec9b2d9ed2bf8060014942faf53167846be6f4` |
| `c02-1` | `CP5L3R58FoldOriginalSpines` | `d0db0afff289b249c5f64f3c98c5144215094bca6bee7382d9cf888bbbff5571` |
| `c03-1` | `CP5L3R58OriginalActiveAgreement` | `4a6d27a99bd50530a0d3de218be3369627aae6cb119cc297e423acc16a80c81d` |
| `c04-1` (reject) | `CP5L3R58ReadActiveAgreement` | `c33134ffb5b72e681bdc379c16d0f56e87c2cb56b55976460cd4a106654cc72c` |
| `c04-2` | `CP5L3R58ReadActiveAgreement` | `31ce2c5931387798cb15cc1b5df8d2cd32df470c22a6b6721e39c177e7738709` |

Proof receipts: `<attempt>/<target>/receipt.json`. Four genuine rejected diagnostics: A05-1 lost the successful output coordinate in equality elimination, A05-2 failed to substitute the observed capability, A08-1 lacked a direct defining import, C04-1 lacked a result-directed dependent pair motive. All rejected streams are retained. The final attempts preserve the same claims.

Separate package receipt `PACKAGE/dgamma/receipt.json` SHA-256 `ba6f1a0df30088eaa10c37b9789f63932c3c71c69f93f71fcc127c5285bbcd19`: zero `Building`, empty output, 207 seed pins identical to L3R57. D receipt filenames/hashes are in `VALIDATION-INDEX.json`. No FULL, no freshness credit for rejects, no cache refresh.

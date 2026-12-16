# L3R57 — receipt index

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/l3r57/`. Base `33ce4490bd476184a0590e7fb541fe03b50231f8` → source `78c5425b314bcec5524a78c4fa6902c5cb17c871`; full-index source diff SHA-256 `b5ed9c57ae4c556fe4933ae2f6536700ea1a9c094662009edb90f0d30852e522`.

All natives guard 18 GiB. proof 2026-12-16T04:34:14.304727+00:00–2026-12-16T04:47:30.653138+00:00, peak 952,156,160 B; D 2026-12-16T04:48:20.270261+00:00–2026-12-16T04:48:49.756866+00:00, peak 985,415,680 B; package 2026-12-16T04:49:10.820612+00:00–2026-12-16T04:49:28.870856+00:00, peak 1,029,275,648 B.
D had 26 pairwise-independent overlaps and at most 4 live natives; sampled live peak sum 985,415,680 B, conservative summed peaks on the actual live intervals ≤1,171,456,000 B.

| Raw artifact | SHA-256 | Scope |
|---|---|---|
| `ENTRY.md` | `7ebe6cfac1a1f1e3602d5adab660795370c5799258767c43c03864c0140b1f57` | Prior verdict, seal, entry and clock |
| `PRIOR-REVIEW.md` | `5fb75d7d621a36fc4dbf8f075f7235e242d7b427b82deb197454f0d0a679e9e2` | R56 independent review readback |
| `RULINGS.md` | `bc93d56a8753658027fa842b12f05b7e92b049161def061f14b3ea743637a635` | B02/C08/C09 scope and precheck correction |
| `B01-STOP.md` | `17ceff2eb0b944046bb59aeedf86ebf44dbbc88b9257489803c48313473c35d0` | Exhausted original B01 and full revert |
| `SOURCE.full-index.diff` | `b5ed9c57ae4c556fe4933ae2f6536700ea1a9c094662009edb90f0d30852e522` | Exact source-only Git diff |
| `SOURCE-IDENTITY.json` | `aa2edec089748ce0c09f7e89612a5be6b862113b4fac109cfe7634d8295747a4` | Source SHA/blob/commit pins |
| `TERM-PATH.md` | `b3de86be314d043f1346dde76ed433770f90d502082ce6fbe1103331bea7d624` | Manual term provenance |
| `RESIDUAL.md` | `b1d951f06a6ba07985bfd0b1d75b6f2e629a36e06a937a7e25bf7b41ca2250b4` | Exact limits and next paired-spine lead |
| `D-PLAN.txt` | `dc372143b78d7927da51405207b1cba0bc20ed698082fa16e1e82406927430a4` | Exact changed + transitive-dependent closure |
| `D-PRECHECK.json` | `95864c567925827c655d5f5adcd307f904c94f5e4d3f9c288dbd31d51a3dfffa` | Ready layers, disk and predecessor cache presence/freshness |
| `D-OVERLAPS.json` | `3b6a45884afb7c9245349bcd9d93a86bb640ca169d306d7c4fa5626f154ee273` | Actual pairwise-import-independent validation intervals |
| `PROOF-INDEX.json` | `350ee23b1d4d1520bfbbe70271083a155639eceb87e779dbad56363fd4d03e27` | All proof starts and guarded binds |
| `VALIDATION-INDEX.json` | `4545e64df05e912e60125a5508c1c5724bb60051e6e3af1adb6c722a50822fae` | D15 and seeded package receipts |
| `COUNTS.json` | `2f21c55665da4583912392a92a9dd79149faef23be0f7d8da8ec96695c8d41f1` | Time and RSS summary |
| `FINAL-SOURCE-GATE.log` | `d4238a2d7d7a20fb0e8c150570f1647b4f57a1b3173faef6a9e9680999f2cab6` | Clean source, unchanged production/freeze/census |
| `FINAL-VERIFY.log` | `f9ff3f854ea5180a693183adfd1ca3dfe11a0dc0dcaaf70c9e47ca8566962eb0` | verify.py --since confirmation |
| `PROOF-PINS-VERIFIED.log` | `0051ebdee5a713e278de8eeaeac7570023681482e00af4ecf3221d7f21cc0b8e` | All 15 proof pins after D |

| Attempt | Target | Proof receipt SHA-256 |
|---|---|---|
| `a01-1` | `CP5L3R57SetRuntimeRelated` | `2fed0f7fd8953b0bbea15634746e5ac13d5be397464a0af0b4ade00b939d6f7a` |
| `a02-1` | `CP5L3R57LocalInputRelated` | `3d4f0003c8d8e4f2e1b32501876e5586616fc28c77018281190980d0860c7801` |
| `a03-1` | `CP5L3R57StageDataForwardRelated` | `7a3a8e7f24e7d1dede014b603d41e94152026b55d451a2cbacdf458a767d7188` |
| `a04-1` | `CP5L3R57IteratorForwardRelated` | `405e18adc5900770758678c91818a6711189c9ff944e210eb5e8accae854465b` |
| `b02-2` | `CP5L3R57ExchangeActual` | `bff19ef9c7b15e3d53af5b8d8ba4dfb0fe090c7b615d143e310ecfccb7bbfa2d` |
| `b03-1` | `CP5L3R57ExchangePath` | `b9377ded96aaed6f1c3613ed52c7047f68f1550089e50bedbe30a2d8d7fcdafb` |
| `c01-1` | `CP5L3R57ForwardFromYield` | `0641c581a5394179ebad2246f623692b81b193355aca8803bd55e8310f8bed7c` |
| `c02-2` | `CP5L3R57NativeYieldFrame` | `218ded940756575cc6350bd6155ede702b811e79c0b0d938c626555a0f8035cd` |
| `c03-1` | `CP5L3R57ExchangeAtYield` | `989107b2c787be91e1697f35d0128858566dcbc5bc5db118ed080afde56503f1` |
| `c04-1` | `CP5L3R57YieldOwnEntries` | `f30ff3eb0c8112413aeab25e214c293784e8042a4f897a986bd3b6f989c99d75` |
| `c05-2` | `CP5L3R57OriginalSpanPath` | `e1077c00ca1111f65983fcc2051cd23c22325077ea1c3ff54a1054890663bad9` |
| `c06-1` | `CP5L3R57ExchangeSpanYield` | `033d5b7832cffec41832baa8191ae98680c06ab1dcec45c23d5e278ac376d7e6` |
| `c07-2` | `CP5L3R57FirstOriginalForward` | `79221e5942d5eeec2a358d264a20045a9409b0eb3bc560ac54df2ba01ffb1a0b` |
| `c08-2` | `CP5L3R57LocatedForwardSuccess` | `42232a2a3704fa1c3f23605464e37c7aa101d7b1165b19acdf1b5c8dc8b979f0` |
| `c09-1` | `CP5L3R57MatchedFirstForward` | `ca338821c087c02de7499c8b5430294c42b3aeb68d2523760a39c89607e76c43` |

Proof receipts: `<attempt>/<target>/receipt.json`. Separate package: `PACKAGE/dgamma/receipt.json` SHA-256 `d0020bef69203366f1db63585e7b38b6407ec88e90a68db619db02367eaa9c58`. It had zero `Building`, empty output, and the same 207 seed pins as L3R56. D receipt filenames/hashes are in `VALIDATION-INDEX.json`. No FULL.

Uncredited native starts: B01-1/2/3 generic equality-to-Sigma inversion diagnostics (exhausted, target reverted); B02-1 attempted whole-function conversion rather than the pointwise actual map bridge; C02-1 needed explicit `SystemState` error type; C05-1 omitted direct `CP4RecoveryModelTrace`; C07-1 exit zero but emitted `Error` (missing `CP5L3R48OpeningGeneration`); C08-1 omitted direct `CP3`. All failures retained. One compiler-free D precheck refusal corrected before validation; the inherited `CP4SupportSolution` seed was not a target or rebuilt.

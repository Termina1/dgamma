# L3R67 — native receipt index

Raw root `/Volumes/Anvil/Work/dgamma-raw/l3r67` (`/Users/vyacheslavshebanov/Work/dgamma-raw/l3r67`).
Source `4df4e312681bbf708cb2033d9ed44ecd8a69c40b` over `0f2885262121b87473114a03aeffa2f95ce7b492`; 16 modules, 617 inserted lines.

| Kind | Starts / passes | First start / last end UTC | Peak RSS (B) |
|---|---:|---|---:|
| package | 1 / 1 | 2026-12-16T09:46:34.378422+00:00 / 2026-12-16T09:46:51.468721+00:00 | 1,029,275,648 |
| proof | 17 / 16 | 2026-12-16T09:39:05.430723+00:00 / 2026-12-16T09:45:50.049681+00:00 | 460,996,608 |
| validation | 16 / 16 | 2026-12-16T09:46:17.685922+00:00 / 2026-12-16T09:46:26.175971+00:00 | 459,309,056 |

All 34 starts used guard 18 GiB; proof serial, package separate. D16/16, 640 inherited ancestor sources/TTCs prechecked, 21 actual pair overlaps (each certified import-independent), at most 3 live. Conservative simultaneous sum of kernel peaks at most 1,252,917,248 B; max monitor-reported live-peak sum 798,720,000 B. Quiet package/207 seed-map SHA-256 `807e0a8df53dd4a9d0e1c0d7b576b59d95da8ddb2ab36da54a252789ae83e337` (same as L3R66); package receipt SHA-256 `ab84923cb8e5170dd181dda38eb5dbfe1ddc8255a2d4dcb9f6c0d3ff0e752b56`.

| Raw artifact | SHA-256 |
|---|---|
| `START.md` | `b6fb45ff15df312c11f373b84b7b8115f7488877a95e85013570ca0312bd43ce` |
| `SOURCE.full-index.diff` | `8900eca8ac3e019018a3f23e3fe1a558a2916e64f581b9e991ae7c5967456164` |
| `SOURCE-HEAD.txt` | `8364da13ed84682c5ca0fac2410cfd56f742b5388d531c9fbcc66889241f603e` |
| `SOURCE-IDENTITY.json` | `6d677b03a145fed5691bdf0fb5923f12fff02810bb33f9c254add07ff0a49ddf` |
| `TYPE-READBACK.json` | `d1e171fc4ad8306709fc8c2cefa12fc8d408b69f42fa556309262967c63226d5` |
| `PROOF-INDEX.json` | `ef7274e2f5d5456d9ccfb2c9fb24cb7e420876fbe1beb84e50db49a2cae42206` |
| `VALIDATION-INDEX.json` | `05b8c9be1a1e406001b02738b6209a3c87c194fe839886a5f16ada12d7985667` |
| `D-PLAN.txt` | `ead99af3156dce5559cd429f4ac8d1e1aca9a0bb22a95577c693b8afb78a7894` |
| `D-PRECHECK.json` | `43908f7517ea2820cbcbc503e9621d1bcfb7c17f313c37f2a475aa977905fcad` |
| `D-OVERLAPS.json` | `1c3700e15b409849d179c0f535ec25adb7585208ba77c4cac98b8d2a3b72a054` |
| `COUNTS.json` | `e57fd61329a6f09f04cc5c94df67eebf28077f81e6997938148a9e37e0cba738` |
| `PROTECTED-LEXICAL.json` | `bcda9effad644001cb35c0720f6c078944ed1f2a25b5e01391318e89ceebadbe` |
| `TERM-PATH.md` | `068ece943c91f79d1c96b87ba341bece4061f4b2852b78e8e6658e18cc187bff` |
| `FINAL-VERIFY.log` | `09595b14bd65028a8471aff8bfa435ee6384df6b1e547c8ebd5ed6e4589686b9` |
| `PROOF-PINS-VERIFIED.log` | `28ee184841af79fc0ff75320731c8c4f2c3bd066c044e3eb29d08ef585099ef2` |
| `FINAL-SOURCE-GATE.log` | `a9e8c7fb032acf780e8eac5d1222973ea63b8aecee5ea68dc36acbf283eefced` |

| Bound attempt | Commit | Target | Proof receipt SHA-256 |
|---|---|---|---|
| `a01-1` | `35e1a9c637c8` | `CP5L3R67StampRetire` | `b37a1408869e60ca1720bdb6d97338e13ac168c53dda0ebb6aeb5618fbd026b5` |
| `a02-1` | `bcd2dede8c54` | `CP5L3R67UnstampRetire` | `b1efbc875556b4887a3c323844c1385973e5274edd15266642969afc5378011f` |
| `a03-1` | `15c0aed5f81e` | `CP5L3R67RetireAtSelectedStamps` | `b57757ac4b0d10b9038866363b9e111812bf0b0da2ca0c58375a23a5f4a1f7d3` |
| `a04-1` | `586d21218bb9` | `CP5L3R67SelectedBirths` | `cb58a4ba62b9cc0805c06cf7125fc3d1680dc7acc735e6be4fa11a39bdf6b313` |
| `a05-1` | `bf0bc1efb980` | `CP5L3R67SelectLeftBirths` | `89d1f154c0ba52240426aa3e12e5eb094e35b3558f5e4fb8bcd4ab57e017098b` |
| `a06-1` | `cdb390a31172` | `CP5L3R67SelectRightBirths` | `93e713b401a45405911122223528170ad51315bb75cb405c2f9a637f1b68d2cc` |
| `b01-2` | `3d2b4e4924b3` | `CP5L3R67AtClosingBirths` | `c26957619c05e4037c4d6d6b68070cd1dff4068672393057e7ad906d6463a97f` |
| `b02-1` | `44a821986941` | `CP5L3R67PortableReadAtClosing` | `adf97c890bcae34726da20a6060b238077b8c66f95273026de04ed60618c477a` |
| `b03-1` | `ab0b2cde0c13` | `CP5L3R67ClosingFromPortable` | `a1b776e1d6197b9dac1fb344afdcbd98b6923aedbe0e8dd14d0c29ebd4dab5ad` |
| `b04-1` | `4376423ec9f1` | `CP5L3R67PortableFromClosing` | `33f16c687b9b8e053406d4b2f9a0d068b653246512d3e4a6e43802b299e1b38f` |
| `b05-1` | `2fa250bc736c` | `CP5L3R67ClosingDemand` | `d35cc4ee12cbb28b8ded43c74bacfabc7bf73a109d7c979098d540b008c3988d` |
| `b06-1` | `fa2fd6235378` | `CP5L3R67DemandToClosing` | `17257875337e61fa5cf2b8ce22aca175275922967235e8f0ff51defee5bfb5b7` |
| `b07-1` | `1a7f039f11a5` | `CP5L3R67DemandFromClosing` | `cb0586a349233759fef472f53e4cd477edd2b00a3d4eb88672a3890fbcb31577` |
| `b08-1` | `22b0f4af9744` | `CP5L3R67PortableClosingIff` | `8ec6cfc9fc02741978c3c41ef1531e5876ae3f8b3cb4d89d61e0f55df8373354` |
| `c01-1` | `34cbe3c25ad7` | `CP5L3R67ResultFactors` | `17d6100e8ec165ded9899eade5330e189f1b783fb1ae6fcbc4211b604e8edad9` |
| `c02-1` | `4df4e312681b` | `CP5L3R67PointwiseResult` | `e5f79dc2cbcfba77c46e3dd4d860cbec98d211554da58ffe69abb6ce7c7c05b7` |

Rejected: `b01-1` exit 1, receipt `2b65d6765cfa25fe31b6d6990355d5858567621cbdc315a8827694607a093f54`. Preserved, not credited. Each passing direct check emitted only its own `Building`, no `Error`, and produced a fresh TTC; the package emitted neither `Building` nor other output. The JSON indices carry full source/TTC/output pins, native times, guards, exact exit codes and receipt paths.

# L3R68 — native receipt index

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/l3r68`.
Source `627f2ff8fe96aba37422e074e2fa99267dfb2529` over `af52f2f356421a2101f295f688feea0aa6b41179`; 10 new modules, 496 inserted lines.

| Kind | Starts / passes | First start / last end (UTC) | Peak RSS (B) |
|---|---:|---|---:|
| package | 1 / 1 | 2026-12-16T10:31:41.874038+00:00 / 2026-12-16T10:32:00.487834+00:00 | 1,029,275,648 |
| proof | 15 / 10 | 2026-12-16T10:21:09.542730+00:00 / 2026-12-16T10:30:40.226289+00:00 | 2,488,942,592 |
| validation | 10 / 10 | 2026-12-16T10:31:32.486994+00:00 / 2026-12-16T10:31:41.441209+00:00 | 508,690,432 |

All 26 starts at 18 GiB; proof serial and package separate. D10/10, 157 inherited ancestors prechecked, 17 timestamp-overlapping validation pairs (each import-independent), at most 4 live. Conservative simultaneous sum of kernel peaks at most 1,228,062,720 B; max monitor-reported live-peak sum 730,775,552 B. The package used 207 unchanged seeds, no `Building` and two empty streams. Package receipt SHA-256 `1fab3207cbf6251d474a42c32c469690aaa6de627bf26f936ba6cdd050c9cc5d`.

| Bound attempt | Commit | Target | Proof receipt SHA-256 |
|---|---|---|---|
| `a01-1` | `fe03ff821a26` | `CP5L3R68EqualClosingParentRead` | `e3b93af92389f7b492939ff779e87fa0fa3e69ad49e5704624863dc118178e80` |
| `a02-1` | `920ce66e1bc1` | `CP5L3R68SelectedClosingRawIff` | `30b253862c76c9227f4abd2d47328faaac92f1c5ccd91d9ce81342381e06a763` |
| `a03-1` | `35aec0cca4bb` | `CP5L3R68AtClosingRaw` | `dbc2ff4a9c349f1ae0b6156ca241523ee9dec10d2a2b4c6f95cf18640832b265` |
| `a04-1` | `74b5afbd7690` | `CP5L3R68ClosingRawDemand` | `12b325b5d2fb46bccde8f9ccd2410780f604cd51d4f139f1b66bb6382e445265` |
| `a05-2` | `e73a466e08a2` | `CP5L3R68ClosingRawIff` | `a4a1258d0122aa6349088eb219eb9f9ce0f7759b19bcc90bf0d2965402380874` |
| `b01-1` | `550bb91c642e` | `CP5L3R68ObservedClosingParentBirth` | `d8b09b5e2966d3df874bf9e324098bba52373149fe846e5753b37ca3135b45ed` |
| `b02-2` | `fd148e74ce12` | `CP5L3R68RootBirthImage` | `6e93869bcff4f7c5fa7e3c1ba404ada7c0d877b7548222d35aa251dd1b6d2787` |
| `b03-2` | `c0b7af0c3914` | `CP5L3R68RetainedBirthImage` | `9a70eb4831eef5bfecf728a503cf137acccd6b870e924b52cf98eba07aad5ac0` |
| `b04-2` | `ba07fa9b2cd0` | `CP5L3R68UpstreamImage` | `dadb4a643fb7507e2fdcb79d55263fe3b9cb88469c42f7618af7216c1ba76579` |
| `b05-2` | `627f2ff8fe96` | `CP5L3R68ClosingUpstreamProbe` | `adc5495eb7f5982f9e571f03c8922d09c217088dda31576bc54c7473a70cccae` |

| Rejected attempt | Exit / reason | Proof receipt SHA-256 |
|---|---|---|
| `a05-1` | -9: 60 s timeout; factored dependent lambda proof locally on retry | `7c8302fa767083fbd8e61e9c0c3d4cad1b44acc2c857ec976f4fa227dfb39be7` |
| `b02-1` | 1: fixed-stamp Refl pattern did not refine; explicit ordinal congruence on retry | `5c13cb7465c37d2f06df468ec78c396bbffeaecadc81685cf3ef816cca8f548d` |
| `b03-1` | 1: missing direct Data.List.Elem at empty-membership arm; import plus explicit impossibility cases | `fb5dc5884b051f35f01c0fadcc865f6539ad17ef649f422e560f9edbf6d4d63f` |
| `b04-1` | 1: constructor lacked explicit observed/index telescope | `d0d7f619cce20e0d8fe482811ce1628f5c118c6de2f3dc924a44305d929b5622` |
| `b05-1` | 1: uninferred `keyEq`; explicitly forwarded original dictionaries | `777792b046e5e44982b60b115bdfbe48756796d95b54f791a922863698723d86` |

Rejected attempts are preserved, not credited; none reached 3/3. Each passing direct check emitted only its own `Building`, no error, and produced a fresh TTC; see the JSON indices for full source/TTC/output pins, per-native timing, guard, exit and receipt paths.

| Raw artifact | SHA-256 |
|---|---|
| `entry.txt` | `09dcc54237cf2a1d00c5514eb37f14dadb454e03356cef896e9a39c9ab81f3c6` |
| `SOURCE.full-index.diff` | `ad408aa12bf0031c64080683daadc515e15999be1cadb023f8976941776fef30` |
| `SOURCE-IDENTITY.json` | `120823b31434630d9879410ba69ba64139e84668ca5494a1fee880a9592ee537` |
| `COUNTS.json` | `d0c3cb91866672aa81ccfff2596be8073ef833cff3a85a6f18f035c8f98d7838` |
| `D-PLAN.txt` | `fa4d7479bec84dd37fb1992ef7071646e50d3b0c0b385c3146445925e16f2a65` |
| `D-PRECHECK.json` | `3b94a52e08d6e64e1480a02d8fd360e8199c79efc6205f18da285cb1a61a56f8` |
| `D-OVERLAPS.json` | `128cd7696fa47d590539057784fdb300cde341639e5da6cd666c19c73b73fb96` |
| `PROOF-INDEX.json` | `a6d308e72db24219d5c427d6c73b2b22a17af52fb893ab7f4552735486f7d729` |
| `VALIDATION-INDEX.json` | `e8540a71b30bba8b5ad23e7a989916ba18107f658b48c2b637ec9a703a4e1320` |
| `PROTECTED-LEXICAL.json` | `6bc88cfdf08a06b87246b0eb1252db63004342768f387da5cc58437f204507a6` |
| `TERM-PATH.md` | `ae5ac1f421ced930114bb6d10b48fb88456dce745d70aec8c80047d7f1e2fff4` |
| `FINAL-SOURCE-GATE.log` | `82f6b7d33a50b1a409c3e5ee6b335b21b6f4b0edff97b8648ea99b61ede39cff` |
| `FINAL-VERIFY.log` | `5353dd338171523ffede04b7f304fb7c9a7a5b18100f80cb68a9219d8f11f604` |
| `PROOF-PINS-VERIFIED.log` | `ea60372d4e62ce682e16a49ee6aca55648a3fa85518ab4ac8f065c91ac28d602` |

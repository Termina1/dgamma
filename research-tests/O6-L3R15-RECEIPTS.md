# L3R15 — receipt index

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/l3r15/`. All intervals are UTC. Receipts pin candidate/source and logs, attribution, peak RSS and exit; passing checks pin a fresh TTC or the quiet package seed set. A nonpass may not produce a TTC.

| Raw path | SHA-256 | Scope |
|---|---|---|
| `START.md` | `cabc0b8d84c16fc52839943ba674688c9e48bc7d01af1b0b5ba1ae1a8908af8c` | Prior accepted source/published seal, start/checkpoint/deadline |
| `START-GATE.log` | `ab2a25e454ec5666c33d95fb3b9d0a1a08349f3f3150e5da17b5dbdf54e861e2` | Initial readback; clean production/census, foreign live compiler reported |
| `START-GATE-OVERLAP.log` | `c97efd791229f37da127203d2ef15c2cea1744cb1fc3dc9ae585bdf99410a0b1` | Expected overlap accepted by house tool; clean branch/tracking and frozen inventory |
| `L3R14-REVIEW-ADDENDUM.md` | `5e69ea4e977ad2dea5983d207103bfca4c731e1112de5c73933b7c957111208e` | Both P2s paid additively without altering L3R14 docs |
| `A01-STOP.md` | `a91a5a644cafb9be85a676be6e7bda88c5c6a52bdc0837fdba4f0624f30ba16d` | Direct combined carrier 3/3 uncredited and reverted |
| `PROOF-INDEX.json` | `52c0281b6f3d9203e62431e75e7b2b02175d173b7685c972155e400ff02b8be8` | 61 starts, 50 guarded binds, 11 nonpasses; exact individual receipts and pins |
| `PROOF-GIT.log` | `54d508ed30d20c981df746d653bf8dd080ac149fd0a0a932f2fb8059d4cdfada` | Bulk ordered Git source, parent chain and receipt footers |
| `PROOF-PINS-VERIFIED.log` | `6e2fb5bf30c8f7ad05a18371113682665357e1fd37a4d010a86fc105a80d1a98` | All 50 guarded proof source/TTC pins current after D |
| `SOURCE-GATE.log` | `dca470b5db1ec6328b44f5331e10e6e66f7a9f1ef2b02572c02e7abec253993a` | Frozen source/statement/census invariants, clean source HEAD |
| `TELESCOPE-READBACK.txt` | `3eb6b0015a63be616e0657ed7bd68a0a957e82c71c4edbf5b389fa374fab922b` | Exact frozen signature and named Type, all binders and multiplicities |
| `DECLARATION-PATHS.md` | `8a83b75639739f706ccec638234c47755cc2b9024329fa04e83b520570af8073` | Manual actual value flow, exact declaration snippets and pins; downstream inventory |
| `DECLARATION-REACHABILITY.json` | `6ed14eff0af4099b13a21aad7b648b046c1ebe9a8fda27bff1efd742feb82b55` | Conservative declaration-level source reachability; checker does not use a module import as term-dependency evidence |
| `VALIDATION-PLAN.txt` | `0951541513f67283a3c0d6264843dc0146343408485dbbd2fdd1b598bfdb7a99` | Exact changed + transitive dependent closure since accepted seal |
| `VALIDATION-STAGES.json` | `eab0e082be9d3d7123d8da08fe3f274ebfb467c336a9b9b62217889370a05145` | Topological light/serial-heavy split |
| `INCREMENTAL-VERIFIED.log` | `5dea5e9c803b168e0cb2e53634b3c38b648abb9def1fb385031987c7c29cbb13` | D50/50 + quiet seeded package/207, individual receipt hashes |

| Validation artifact | SHA-256 | Native interval (UTC) | Count / guard / max peak / max live-peak sum |
|---|---|---|---|
| `package/dgamma/receipt.json` | `b8ede2f7be605810ece4432a5e00e5503948fb70a26be7a6f5ba068f3d839482` | 2026-12-15T05:26:33.567071+00:00–2026-12-15T05:26:51.100374+00:00 | 207 quiet seeds, zero Building / 18 GiB / 1,029,292,032 B / 1,029,292,032 B |
| `d-light/result.json` | `7051bb408d1099d25cebb6bf4051a09c2ff1bc82f34371d73284cdac7729b115` | 2026-12-15T05:26:51.514629+00:00–2026-12-15T05:26:54.993803+00:00 | 21/21 / 18 GiB / 314,277,888 B / 959,168,512 B |
| `d-heavy/result.json` | `76002152df27b7fece75f628beae228fea3fb5400b2d5c6cdc506460403215e5` | 2026-12-15T05:29:35.048783+00:00–2026-12-15T05:30:09.621429+00:00 | 29/29 / 48 GiB / 5,809,930,240 B / 5,809,930,240 B |

| Final checked declaration | Guarded proof receipt | SHA-256 |
|---|---|---|
| `CP5L3R15CrossedReductionPlacement` | `a10-1/CP5L3R15CrossedReductionPlacement/receipt.json` | `13e17684bbceed35af71e38e2f03aac450ad45a901ed0e3602206a8a465754ae` |
| `CP5L3R15CrossedDiscipline` | `c11-1/CP5L3R15CrossedDiscipline/receipt.json` | `9656a51d73873bb7082a03ac03bc87e7e4771454243c47664a97a4c40360a15e` |
| `CP5L3R15CrossedNativeInputs` | `c12-1/CP5L3R15CrossedNativeInputs/receipt.json` | `57a74765d720100e064c5ebcf0f3d718d8d8a7c5744ed55eb2fe03615d8a3aac` |
| `CP5L3R15CrossedCapitals` | `c13-1/CP5L3R15CrossedCapitals/receipt.json` | `f70120ce9f307a50c1e5882f1a681977204b46614ad5df9d02dcbe5252d2b87d` |
| `CP5L3R15CrossedReplaySuffix` | `c14-1/CP5L3R15CrossedReplaySuffix/receipt.json` | `6b663d9acf313f93b980c952c4e00994c343a7d6deb15b7458f63a487addc9bc` |
| `CP5L3R15OriginalEndpointRefuted` | `c15-1/CP5L3R15OriginalEndpointRefuted/receipt.json` | `f3b9fe7bda8f9f7b3f209e43f6a2de99033c77594a62475f31c2dae966d7e586` |

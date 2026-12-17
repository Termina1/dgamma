# L3R24 — receipt index

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/l3r24/`. Times are UTC, 2026-12-15. Source `281bdeb9d984e4102f3e9629d40614c3e569f8d8` → `314ef1e8208e00baa1ab19f7b98021a231e70531`.

Proof native interval `2026-12-15T13:30:26.103542+00:00`–`2026-12-15T13:41:59.591042+00:00`. 20 starts, 18 guarded bindings (A 5, B 3, C 10) and two uncredited nonpasses (A 1, B 1). Proof natives were serial; all 18 GiB guard. Largest passing proof peak 347,799,552 B; largest uncredited peak 229,408,768 B.

| Raw artifact | SHA-256 | Scope |
|---|---|---|
| `prior-verdict.md` | `aef0884b2d4a24a92f40757cce60fef3a113fc8aab76bafdd17f8dd687564889` | First record: R23 spot verdict and accepted seal |
| `CLOCKS.txt` | `b2b4ca47b1ee180a7d07221d2dc87a68f6badec1c7112b98912ac7d4711c8240` | Shift entry, checkpoint and deadline UTC |
| `SOURCE-GATE.log` | `f21f25d521a54acf44d317611da96bb465b3a1740a2d6ee0da6f063bf2727fe8` | Clean source gate, production and R205/census |
| `SOURCE-CLOSURE.json` | `902302c9b39284ae4f8998a56e851f0dc8ea0d6aba54e8ce56a00d2efc7da613` | Tracked textual dependency closure, source and Git blob pins |
| `PROTECTED-ALIAS-REFERENCES.txt` | `8a75d64f1c19b04bbc242c9b2fd30de0fca4f35d45cd67c8b2b1c3025d1ae3d6` | No protected unresolved or deletion declaration references in that closure |
| `PROOF-GIT.log` | `855a33141dc646b33f79550a166b816ed3dfc9221829328f10892d34ea34c6b3` | Guarded bindings, parent chain and receipt footers |
| `PROOF-INDEX.json` | `a9e1ebfc784e61b26245319d5dc5b43710395ac25a434ecbc4373d3bad8e8b43` | All 20 actual proof starts, statuses and receipt pins |
| `PROOF-PINS-VERIFIED.log` | `fefc6a59fc98445d9598ac275f00d7ec0936ec56ace0ac133f9fd3ec0e3911c5` | All 18 proof receipts reverified after validation |
| `VALIDATION-PLAN.txt` | `c42a9909192635c697df00f8ac172b509567843798d02ae48dd433a40d359e06` | Exact changed plus transitive dependents plan |
| `VALIDATION-STAGES.json` | `1261039463af07bfec14d2b2c019b7e886b465a888a546a8eaf80d4d1454fda5` | All incremental and package receipt pins, interval and RSS accounting |
| `INCREMENTAL-VERIFIED.log` | `2cb39824489dce7c880833d5e42ae00b09e6a9b5f90b2d59409d83ae43ae8ae2` | D18/18 plus quiet seeded package/207 |

| Validation artifact | SHA-256 | Native interval (UTC) | Count / guard (GiB) / peak RSS / monitor peak sum / conservative peak sum (B) |
|---|---|---|---|
| `package/dgamma/receipt.json` | `f0738a2c079059f4b63a6c63e69ceb0597515936586bc4f1654f81c3575fb4fd` | 13:42:27.448441–13:42:44.750629 | 207 seeds, zero Building / 18 / 1,029,292,032 / 1,029,292,032 / 1,029,292,032 |
| `d01-light/result.json` | `8bc61fa0707a53201122dba1afeac201d4fa901063ee4603e6d4d4ad38319bd3` | 13:42:45.183750–13:42:51.604143 | 18/18 / 18 / 346,898,432 / 837,042,176 / 1,207,549,952 |

Up to four pairwise transitively import-independent light validation natives. The conservative bound sums terminal peaks of natives with overlapping individual intervals. No validation failure or cache-refresh native.

| Selected result | Guarded proof receipt | SHA-256 |
|---|---|---|
| Place the first stamped removal in genuine A9 domain | `a04-1/CP5L3R24LocateStampedRemoval/receipt.json` | `47641595c348a59612ffc73ac9b1bfee2d57e0f5e30cc57836a476e6bf91a29e` |
| Start at the actual fresh retained birth and frame the generated parent | `a05-2/CP5L3R24RetainedRemovePacket/receipt.json` | `f03c9289fc682032701508c645f5571ddbb0b7f716e4f68344aebe0268f02eb1` |
| Later same-name final stamp must be strictly newer | `b02-2/CP5L3R24LocatedRemoveForcesNewer/receipt.json` | `40e316845ddd0e9d927f2545de7f8eaf26536cd643e51a657dc97c6cb4bc6c37` |
| The removed packet stamp cannot recur | `b03-1/CP5L3R24PacketRemovalNoReturn/receipt.json` | `db986e31be6249167426cf1fa7e91af6664c418024ecb3beafc275cad84d33a2` |
| Preserve kind and stamp backward from a removed right peer | `c04-1/CP5L3R24A9EnsureRightPeer/receipt.json` | `38c9b1d33097b2ae2c3d395d4c9e4fb6d8227c6a9dbf1ee702c460a66be604b4` |
| Preserve kind and stamp forward from a removed left peer | `c05-1/CP5L3R24A9EnsureLeftPeer/receipt.json` | `337d0085dfcb7193501853411b24a8c8dc963d880b5ecfefa9f01330c4ccd37b` |
| Both strengthened final-index queries on the actual CP3 fold plus A9 | `c09-1/CP5L3R24ResolveAcceptedA9LiveQueries/receipt.json` | `ec2af55647ea25de10136b6ac1f299a0026bb14b4355db5cd1533757f2b906b2` |
| Exact O21 same-inputs historical map | `c10-1/CP5L3R24ResolveO21SameInputs/receipt.json` | `918314752fa3aa030c199dee864b5beb60b8eb9b8acf7cc5914ce9565cf16ca3` |

Uncredited nonpasses: `a05-1` (missing direct `Metatheory` import), `b02-1` (reserved identifier `prefix`). Both returned exit 1 and had one correctly attributed `Building` line. The proof index points to the original candidate and diagnostic; neither has a binding.

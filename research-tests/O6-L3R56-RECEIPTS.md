# L3R56 — receipt index

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/l3r56/`. Base `4ecd1410c8db3d17ee7db50ab2d3921f970ee0db` → source `39b298584170a2ded58ea12ed59d66018b3d57d9`; full-index source diff SHA-256 `e4969fad13f1e6d754d32bd78c69cca479891a71b36742592e33c0b21dcc4657`.

All natives guard 18 GiB. proof 2026-12-16T04:12:37.307238+00:00–2026-12-16T04:25:23.750719+00:00, peak 409,223,168 B; incremental 2026-12-16T04:26:20.380511+00:00–2026-12-16T04:26:29.608884+00:00, peak 409,190,400 B; package 2026-12-16T04:26:29.941907+00:00–2026-12-16T04:26:47.918321+00:00, peak 1,029,275,648 B. D had 51 pairwise-independent overlaps and at most 4 live natives; sampled live peak sum 1,005,371,392 B, conservative summed peaks on the actual live intervals ≤1,187,381,248 B.

| Raw artifact | SHA-256 | Scope |
|---|---|---|
| `PRIOR.md` | `798851c0d7aa768db9fcaa698d93247b87036f7dc1d31428658653748811f7e2` | Prior acceptance, publication and review readback |
| `SOURCE.full-index.diff` | `e4969fad13f1e6d754d32bd78c69cca479891a71b36742592e33c0b21dcc4657` | Exact source-only Git diff |
| `SOURCE-IDENTITY.json` | `33baf23d58b6ca392d0ce8a9e1ebbb9e0765970f2e43026a0414b16907b206bf` | Source SHA/blob/commit pins |
| `TERM-PATH.md` | `625f29e38624898b3b781e8cdab3b631d5cb43642e88293ba6055b72a012089f` | Manual term provenance |
| `RESIDUAL.md` | `88a41633abc860e51be1a2f853169a757ae0d212b7cee2e1d22cd0a54c8d682e` | Exact limits and proposed next exchange |
| `D-PLAN.txt` | `74453edffb228949fa2646b4c41719b87e6ce32ebb6377296feae2374c72dcf0` | Exact changed + transitive-dependent closure |
| `D-PRECHECK.json` | `971f93fb805e818eebffd2c2ca20b6e9e3ada8ef5a7358265ee7bfddae5af124` | Initial disk/ready layers and 142 predecessor source/TTC observations |
| `D-OVERLAPS.json` | `ee4ee463c5b58c5ae43cc16f9ec94ac6ad46dd11f0180b2bd29865f63ca700fc` | Actual pairwise-import-independent validation intervals |
| `PROOF-INDEX.json` | `dd90da986af3561e1eb79ddf2996eab5e010d6143a65a2ca4e93277fb99fba6b` | All 29 proof receipts and 26 binds |
| `VALIDATION-INDEX.json` | `0eae7a7a26487946cea150e7acad0ab6596b8264fd6a1cafdd7eee36f400fc43` | D26 and seeded package receipts |
| `COUNTS.json` | `d4d1d64647222b827c091a8d4c313f71063c74a9f3eeffd184652acdf7cba338` | Time and RSS summary |
| `FINAL-SOURCE-GATE.log` | `4cc1662fe709262a73af9d4634a258c79bec81c6537afedcbbb24bb146c92ec1` | Clean source, unchanged production/freeze/census |
| `FINAL-VERIFY.log` | `d3c19e76f88fd981603c7443ae674a6d086d5c31afb20615850de2e73814b224` | verify.py --since confirmation |
| `PROOF-PINS-VERIFIED.log` | `72e249775dbfcc4bf777fe67d7a35473fdbb15cc8348b193d6e7f3fd2398143f` | All 26 proof pins reverified after D |

| Attempt | Target | Proof receipt SHA-256 |
|---|---|---|
| `a01-1` | `CP5L3R56ForeignPath` | `4d9a48348a5471135f6df90723e419d8536492f360b0640ae7b28f22e24ea9a0` |
| `a02-1` | `CP5L3R56ComposePath` | `59addf0e8b5193ab15ef5a2fbffb0b5bde512ca3fdcdc7faa6fd390e83ed5463` |
| `a03-1` | `CP5L3R56ReplayPath` | `2bceba72cfe967a43f76cdaab0a544e9eddf68ec3aeface3538c4d32eec06951` |
| `a04-1` | `CP5L3R56BeginProjection` | `7152183a6874f23d6f2ec21a90d2bfeccd4e47999af627a4137602a2f17c3e23` |
| `a05-1` | `CP5L3R56ClosedPath` | `f27bfcbe2839614193b6382fcbec2dd699b82db759a0327003b3b561824fafdc` |
| `a06-1` | `CP5L3R56PathOwnEntries` | `acb3fd33da620ec3835fa263ccf5c3ffa912acfb2bfe8821fe9b36fec64b3a97` |
| `b01-2` | `CP5L3R56PhysicalForeignPath` | `b640d10527109e8a3f6552441a95e6604403b6ffb04539df4b931493286f0578` |
| `b02-1` | `CP5L3R56ClearEmptyRelated` | `9f178776632fd24b81cbd869ca20bd6fda5f05ff207f992f1cc0634cbf2c2afc` |
| `b03-1` | `CP5L3R56InactiveOwnProjection` | `0bb28a672220fb20a1f5726bf27521e0d166866a2cc0178aa1452bc67ce10a29` |
| `b04-1` | `CP5L3R56PathTrack` | `55ac95a5aa88a9b620ba3c3c87d225a37f2b8b49a931b013db17ce6fb33c8818` |
| `b05-1` | `CP5L3R56TrackInactiveHop` | `9c91ab3d8b999819b1501741c16dce078b235d7c740a4e598060ddbc73227524` |
| `b06-2` | `CP5L3R56TrackInstalledHop` | `66ac87b837cccda817cb1d18958afe5b8b06f5de5f5f0fad029db887552bc290` |
| `b07-1` | `CP5L3R56TrackCheckedOpen` | `0ccf842b1818b5525ca9f9c22252a75ddcaf79283577131c9cf27496723978ad` |
| `b08-1` | `CP5L3R56TrackCheckedClose` | `28196b16b3e189d6c29854e2188d38a56b9cc17798cebda47695f1538dbe0f20` |
| `b09-1` | `CP5L3R56TrackOriginalPrefix` | `c769eaecfb2724965c4422ef1937b758be55fca44d39d8b62e773bf313deadfd` |
| `b10-1` | `CP5L3R56InactivePathFromEmpty` | `84315c51406e359aaddff3b747dda07326ca91b65f69ff1dff5cbd442d048df7` |
| `c01-1` | `CP5L3R56LastOpeningPath` | `dca41b54b5393faff4e6c747bbb0738ef283916d5441dc958fcea27a39380150` |
| `c02-1` | `CP5L3R56FramePath` | `2297249bf2faccb33ae68e8f44cc768e4c8505baad179287630ab6be762beb7b` |
| `c03-1` | `CP5L3R56FrameSegmentPath` | `db627d01faab772cc0fa4cf5027140435f6b73507782af828bfe1a05e2258251` |
| `c04-2` | `CP5L3R56FirstSpanPath` | `7db798c75d9f48d2135e056d4a156886b98131e05f8f0399f2b0b0f6bd61ab60` |
| `c05-1` | `CP5L3R56PathOutcomeAgreement` | `8a46aec1c47da3708d21d26cc0fa5fb739924e774c0413806a3445212bc03579` |
| `c06-1` | `CP5L3R56FirstOriginalPath` | `ee5cd6b949131521988fbe85452069ef75953ef2bd665a47cf3aebb2be376f19` |
| `c07-1` | `CP5L3R56FirstOriginalOutcome` | `fe178feb2078891e119e001e627e6ec7f108973b3cbd2a107c3d4219e1009ef1` |
| `c08-1` | `CP5L3R56EmptyOriginCapability` | `5790aa4f468c32ef0c9bf9560bbe0320b4c568a26f085ecdade4cf9dd1583b96` |
| `c09-1` | `CP5L3R56EmptyOriginLocalInput` | `1e1bca4d461e1325808250a9bd4ffab645cd576c8e0b4e1afe8aa6fa5a9e5733` |
| `c10-1` | `CP5L3R56MatchedFirstUndo` | `09135e2904e89f138c6296c073661201e532b5f0417fcc50bfa3ec3851ff298a` |

Proof receipts: `<attempt>/<target>/receipt.json`. Separate package: `PACKAGE/dgamma/receipt.json` SHA-256 `80b4fee8f3bc73f87b889b9a010c0ba0b0a6e859c831c8e460eac2d2d7737f29`. It had zero `Building`, empty output and precisely the same 207 seed pins as L3R55. D receipt filenames/hashes are in `VALIDATION-INDEX.json`. No FULL.

Uncredited: `b01-1` missing direct Coeffects import; `b06-1` inherited embedding helper tied the bounded and original endpoints; `c04-1` omitted explicit constructor parameters. Each native built its own target only; failures retained, not credited. No dependency rebuild or refresh.

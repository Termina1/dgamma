# L2R97 — receipt index

Work-relative paths. `proof-index.json` indexes the exact candidates, source/TTC pins, receipt/log/RSS digests, and guarded binds (including superseded A04-1). `source-blob-index.tsv` couples the 22 current blobs to their proof and validation receipts. `validation-index.json` contains exact validation targets and all 207 package seed pairs.

| Batch | Natives | Jobs cap | Guard GiB | Own Building | Peak RSS (B) | Recorded monitor `livePeakSum` (B) | First start UTC | Last end UTC |
|---|---:|---:|---|---:|---:|---:|---|---|
| `proof` | 32 | 1 | 18 / 48 | 32 | 349,716,480 | 349,716,480 | `2026-12-16T01:37:08.400779+00:00` | `2026-12-16T01:55:02.767819+00:00` |
| `d-light` | 14 | 1 | 18 | 14 | 313,933,824 | 313,933,824 | `2026-12-16T01:55:43.159183+00:00` | `2026-12-16T01:55:50.320428+00:00` |
| `d-heavy` | 8 | 1 | 48 | 8 | 343,097,344 | 343,097,344 | `2026-12-16T01:55:50.668763+00:00` | `2026-12-16T01:55:57.093025+00:00` |
| `d-package` | 1 | 1 | 18 | 0 | 252,329,984 | 252,329,984 | `2026-12-16T01:55:57.433175+00:00` | `2026-12-16T01:56:13.620663+00:00` |

All batches serial. Caps: 60 s light; 150 s declared-heavy; 120 s seeded package. The recorded `livePeakSum` is the stored monitor field, not an independently measured concurrent maximum. B05 recorded a wait for a prior heavy monitor before starting; no dependency rebuild or cache refresh. Both package streams empty.

## Proof rejects (retained; not refutations)

| Attempt | Disposition | Receipt path / SHA-256 |
|---|---|---|
| `A01-1` / exit 1 | Explicit family arguments missing in the source-guard result type; A01-2 passed. | `dgamma-raw/l2r97/A01-1/L2R97ChildSourceGuards/receipt.json` `0d5490f490a89a704a785774841c942455b091a10af0aad81200ddff654b6d58` |
| `A02-1` / exit 1 | Missing explicit Bool-indexed family on the old-parent read; A02-2 passed. | `dgamma-raw/l2r97/A02-1/L2R97ChildGuardsUnderRoot/receipt.json` `050ace053b0aaf937437533953d465e5a331dd0be24a9e1636697174eae7f087` |
| `A06-1` / exit 1 | Missing direct PacketPayload/EmptyChildPayload reduction imports. | `dgamma-raw/l2r97/A06-1/L2R97RestoreChildHead/receipt.json` `7457cefaa231d78f1b102f78f7a7d1582505eef1181bae9d2b44f0d973d038b6` |
| `A06-2` / exit 0 | Missing direct ChildRootFrame and uncovered cases for evidence used as a runtime pattern. | `dgamma-raw/l2r97/A06-2/L2R97RestoreChildHead/receipt.json` `1800fd419ed522039ba567b8f5cf768a9c6b9c4014186338f8a981c962ffbb85` |
| `A06-3` / exit 1 | Local dependent `Fired` source metavariable; exhausted, reverted. | `dgamma-raw/l2r97/A06-3/L2R97RestoreChildHead/receipt.json` `e8c59da43ef429e45578a36c1949f1c2a1552f60315afa9eb5d90887a51fc9ca` |
| `A06-prime` / exit 1 | Authorized explicit-index-only check reached `checkedOriginal`; rewrite did not align the actual parent/action with the recognized one. Reverted; not a counterexample. | `dgamma-raw/l2r97/A06-prime/L2R97RestoreChildHead/receipt.json` `a5e4f2b011e2d4e650d2b1f50de1a2a21c4d7706db4662bce237cb189995b1de` |
| `B01-1` / exit 0 | Missing direct list membership imports; exit 0 with Error. | `dgamma-raw/l2r97/B01-1/L2R97LookupUnderNativeChildRoot/receipt.json` `bb0df209b13e9fdbdf85fba375bafee52ca12cfcd3bb2b28fe20b10215779a5f` |
| `B01-2` / exit 1 | `Yes _` did not reduce dependent lookup. B01-3 generalized the head and matched `Yes Refl`. | `dgamma-raw/l2r97/B01-2/L2R97LookupUnderNativeChildRoot/receipt.json` `2f804a6b4c98e4df83ecfb7538c9776263d2a18ae1875d6432047b264b8e7764` |
| `B08-1` / exit 1 | Missing direct Coeffects reduction import and explicit child/moving indices; B08-2 passed. | `dgamma-raw/l2r97/B08-1/L2R97RestoreBeginHead/receipt.json` `ce4a0afa192945f722eac29fe933f01e5e80a87f4517bb263b4598062effaf18` |

Supervisor authorized one A04 supersession (source/born quantities only): A04-1 is a historical positive, not a reject or a currently pinned check. Supervisor also authorized one A06′ check only and two final C units to join actual B08→C07; no A06 further retry.

## Exact evidence pins

- `dgamma-raw/l2r97/START.md` — `008d47208a6f12bde77738c42b4bfeff69de1445ffa89ba256256cd3545034d3`
- `dgamma-raw/l2r97/PRIOR-READBACK.md` — `2ecf326dff61974e07eadcad3400734fa1e263005937d2c01bee30ce0f93d6cf`
- `dgamma-raw/l2r97/NEXT-NATIVE-RESTORATION.md` — `c0bf08a0dc5093d5d556f2625039417cbbba3f3f69d762c042966c145a92a49c`
- `dgamma-raw/l2r97/A06-lexical-prime.raw` — `536e6687b226301d294da63ba5865e51079b30a6d2653756925c16b16abcb155`
- `dgamma-raw/l2r97/O6-L2R97-AUDIT.md` — `4759578d2f632024aa983c9eb075b1b4de899700853b07c18a910109a8deae9d`
- `dgamma-raw/l2r97/source-head.raw` — `04811863220ce3584457e0fd9fed5006aad1d239afab606a1f35c2e946527e03`
- `dgamma-raw/l2r97/source-status.raw` — `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`
- `dgamma-raw/l2r97/source-ls-files.raw` — `049b2daa07b940c567e2b807c1a493fd8c725e9d2ad1d4171bd8dceb1f73ac09`
- `dgamma-raw/l2r97/source-commits.raw` — `076d6f68d0ed560e7684b9e41dacf452a78c641fbf965b78e820bab632f9271a`
- `dgamma-raw/l2r97/source-numstat.raw` — `95c65d7fd5887508a465db6aa328e1a489f9ea542ac3a1514222dbde6d63dd69`
- `dgamma-raw/l2r97/source-blob-index.tsv` — `a3b0308e4988c73f903a1587c7764d0421fb5f72661e3d3eab9e1289bad316c9`
- `dgamma-raw/l2r97/proof-index.json` — `a95b9d560ae73e8fbf527c5269c15a21f5b64c593e2662ee6f71e2b1f67dea3b`
- `dgamma-raw/l2r97/proof-pins.after-D.log` — `87df59a744ec7fb721728794d4dd825b5e72960146a764a93e89499607c63df1`
- `dgamma-raw/l2r97/validation.plan.txt` — `f565d0b5a3b86af85d61538453ec6afb3f03b4cb153f9c93ef6fe86724a69cfd`
- `dgamma-raw/l2r97/validation-groups.json` — `91b82e8b0ebf03358d4eb430954945558e12d419535e43e89446f617ac8db87c`
- `dgamma-raw/l2r97/validation-index.json` — `f0a6f768cce01e48b49f40fd7a805009deedc8a358faf200dc70c3042cbef5e6`
- `dgamma-raw/l2r97/final-source-gate.log` — `98f4aaee941e6f80517a29e1d018dca8267f7e1880c41c0e7cb4784127165c07`
- `dgamma-raw/l2r97/post-validation-gate.log` — `8e164584b4bf8f5659465de49ec8501667c3d8f3919d2c0fc6afb2dd991c0ed0`
- `dgamma-raw/l2r97/incremental.verify.log` — `792189858debaf1eb9bf3cce9d74ee99abb2762212f6152d8c88c11d9846db0d`
- `dgamma-raw/l2r97/d-light/result.json` — `f7d527a2de5bdf325037d1a6e9dda1bf3f043169b8d23408bb6ab6fca3915852`
- `dgamma-raw/l2r97/d-light.monitor.log` — `96caac5bcaee4afdcef0779a3816b608a2efbd28a167dffab273a6f1df9bba44`
- `dgamma-raw/l2r97/d-heavy/result.json` — `a5bc594922a266bc3a76ac625597014aee57dfe34702b6360fff51482a98abc2`
- `dgamma-raw/l2r97/d-heavy.monitor.log` — `82af08d09743bb514d395f937085471bc2e7fb5b0625b6bac66dd2c82eb6c8c5`
- `dgamma-raw/l2r97/d-package/result.json` — `ff7c46a8388e119c526eaa991a402954f20b081315d2072e8a309ab90986b175`
- `dgamma-raw/l2r97/d-package.monitor.log` — `69e1704f3adcff5d721d47ccbc7f8d0821dfa101bef91a6c825f872b853b3a47`

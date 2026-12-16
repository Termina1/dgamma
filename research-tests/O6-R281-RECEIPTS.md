# R281 receipt index

Raw root: `/Users/vyacheslavshebanov/Work/dgamma-raw/r281/`. Paths below are relative to that root. Source base `7e3c63142b937120732b448feb218c61c4956440`; source HEAD `ff779d74eee09108b0353e08204d53cd019f593f`.

## Guarded proof binds (13) and incremental validation (13/13)

Every successful native exited 0 with a sole own `Building`, no Error, and fresh TTC. Each proof source/TTC SHA pair matches its corresponding D receipt. Proof and D were serial under guard/48. Maximum measured process-tree peaks were 6,799,212,544 B (qualified proof) and 6,820,364,288 B (D); longest qualified proof and D were 52.121734 s and 52.221747 s. No inherited recredit, V refresh, dependency rebuild, interrupted native, or FULL. `FINAL-PLAN.txt` contains exactly the 13 new modules and no older reverse dependents; `FINAL-GROUPS.md` records dispatch.

| Bind | Proof receipt and SHA-256 | D receipt SHA-256 under `FINAL-D/<module>/receipt.json` |
|---|---|---|
| `303e374025` | `A01-1/R281CarrySealedCursor/receipt.json` `1b454f6b6dd5b079c916154b7e6da3eaef0ceb4b7b58437fba3be66771b442a9` | `224f2dd844571c1d724fdd317d7297f1eef7d7dd29c351bf04747b48b90070db` |
| `8d19918dc6` | `A02-1/R281ReplayOriginalToCursor/receipt.json` `ffb01298638541447ba539c39598c4b8c8f4a0cf0bdcb594af0eb521fdcc305e` | `e91edf70a20f0c48fddf7a62d1729398eaec7599ce75a228176756a8d5a11e84` |
| `98268d0cd5` | `B01-1/R281ReachedNextCells/receipt.json` `416bdd802bd8f1280f41fb481dbf122c85f4a1df282f25c76b8b31696a26d347` | `c42d7dbbf6bcd68371f830946f8b087829ba57a72a29bab4ff2e9292bcecfa52` |
| `194abafacf` | `B02-1/R281MapOriginalNextCells/receipt.json` `367a4a9ff2f4c40ec569137f6cdf59d9a95c3c7c9cb3a9668cacdf09d82ef8a8` | `32932b2913b014f89d774c29ee2dad097870f3efa6941458bfed3b312a51b7c3` |
| `9c0316baf7` | `C01-2/R281MeasureReachedContact/receipt.json` `5e93bbbabcb54ae7c546321cc21ae0a8ad1e7613d7c7a72352e92460ed81e4ce` | `677670b9f846a294830f2d18b9a6e1b2269c3acec8081b1f6223c94740bdce61` |
| `728e13d5a0` | `C02-1/R281ReadReachedControl/receipt.json` `77894597fd9d584c7cedca5513db2370e8c94cc10b8e91b9d00da515b094511f` | `7e8a694be07790545ec89cfb58a9b5ac5568ad20aea99a2b6e67356cd6edc2be` |
| `c569bed4da` | `C03-1/R281InspectReachedActivation/receipt.json` `2e80273acc27a4ae447f9f9b1fc8b36ccabfeddb8815ad605b114ac3d7a41917` | `d8464f46aa3d19f0510665cd97a92667a194d3eda4df81fd57fee2ffc368edf1` |
| `3e1f76a0a4` | `C04-1/R281ReachedLeftRefusal/receipt.json` `16cc3f877f325736a4de2575841b4cf086a763d56bd1264f884fbc0b12f2c67d` | `a11d093aa9f2fc68bf90308c31523f70c2aab528c9d9855832aea46f6cc40da3` |
| `4b203f783b` | `C05-2/R281InspectReachedLeft/receipt.json` `29e482a72476fbe2fa92a37f8a240f7acf218bfb95d48afc1593ef722b16c2fb` | `28cef71632e88ce8d528eae68caf49feed98eb4e3039eb79d3fd3f54861d82d4` |
| `cf127e4c76` | `C06-1/R281ReachedOASuccess/receipt.json` `197c543cafde0b57a80a07fc2ea29397d0e86ec7f32ba1f7a2eeb58749085244` | `0304610105b9e0b6cd69787e2e3bbbe46c19efd343777bc7807afccda80ac1bc` |
| `638b09b10f` | `C07-1/R281ReachedOARefusal/receipt.json` `7253172c4e94d07d11f7e6e4fbdabbc8f60a38183f5f5d02f83929e5496f9fe9` | `557981633c753dfdf372f80a6d17d13a02eb40e5a7693071d5dbc3b71ae6a843` |
| `08453350a1` | `C08-1/R281ReplayReachedOACell/receipt.json` `343a3cbb777ee71ace3c11b989ffb7ad9c3790f2f59b5e6c53494cab5d879841` | `857f88148617091e72a9ae5e9042d08556d65b980b82f5a2ce27e34bc3e254ed` |
| `ff779d74ee` | `C09-1/R281ReplayOriginalThenNext/receipt.json` `200b0aeee4604049ace18e8fdfff45513e979889571759820443dbd8e4707425` | `d53fa522c132359abe9880617836df4c14b5104d1f9d600d1b201337311281aa` |

## Rejected proof natives (2; no credit)

| Receipt | SHA-256 | Reason |
|---|---|---|
| `C01-1/R281MeasureReachedContact/receipt.json` | `ed81242ecd9293a96e205187a26b4b06317304db366350925bbc5e112555d539` | Dependent pair Refl refines the left remainder to the right head and suffix; use a wildcard for that refined binder. |
| `C05-1/R281InspectReachedLeft/receipt.json` | `6527d806c6bfca69fa406f885f7849ee7a43fba5583f197a725b9d1339276e27` | Missing direct defining import `DGamma.Coeffects` for `lookupBinding` in the reached-row mismatch branch. |

## Seeded package and gate

- Separate seeded `--package`, guard/18: exit 0, zero `Building`, empty stdout/stderr, 207 unchanged seed source/TTC pins, 17.057582 s, max 1,030,995,968 B. `FINAL-PKG/dgamma/receipt.json` `8eda99d4a3431d974ae20f2f9989c9f5b9c76a440a862429909c07a004a17f70`.
- `verify.py --since 7e3c63142b937120732b448feb218c61c4956440 FINAL-PKG FINAL-D` reported `INCREMENTAL OK 13 + package/207`.
- `gate.py main 7e3c63142b937120732b448feb218c61c4956440 --others-live`: source ownership, clean tracked/index, freeze and `[1,2,0,0,0,1,0]` verified; no compiler candidates at sample. Source range `git diff --check` passed.

```text
521435386ee19a6174b49731d88dd5a39c7e6514a1a33d64c9a935504a1c8c36  START.md
aa4d8aa3e264d9ddde4a6388f72707b261fcddede01ca21d8adfe36724c798b2  R280-P2.md
2e7bf3e856e3be67411bc680b4c1e42331ea7beba90cafb2d263866107981aa2  SOURCE-D-INVENTORY.json
b119e75ce06cbec9d86a9a0f163ce2c81ad1b5ed1270fb48eb253b68c298425b  FINAL-PLAN.txt
266a77a4302c376828fd52d5178ac227cc4ddf0f177ea3a5b2a64a0d6bd07154  FINAL-GROUPS.md
bbe2f996322c449911e13b2ed29f4e963bb4b2e6576af5ad1e1885fa2e27f009  FINAL-D/result.json
030667ad43eac869fe4e15c2d27249c793de5c6898fb5dae04ae162d38b88557  FINAL-PKG/result.json
f63470f2c14d334af0d524964a4856cea7ab9e55410a30ae83024b15028aa13c  FINAL-VERIFY.log
dc84ceec85718ed557fab83934a3531f54159451c00bf0bb9547e469027e2c38  FINAL-GIT-GATE.log
f659419462a7aa7a78d1a70290adb5cfffa7a0e3d57db67b4da47aada10f97d6  NEXT-GENERAL.md
```

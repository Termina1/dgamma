# L3R18 — receipt index

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/l3r18/`. All intervals UTC (2026-12-15).
Source interval `d276086873cfb01b05b1384bfe4fec4fc4406b17` → `f7ff1b088b2dd53d66498820315ec74e550442f3`.
Proof native interval `2026-12-15T07:24:59.745343+00:00`–`2026-12-15T08:04:56.008189+00:00`; largest proof peak 8,874,098,688 B.
Each pass pins target source, TTC (or seed set), stdout/stderr, exit and peak. Nonpasses remain in place without credit. Monitor logs retain any declared-heavy waits.

| Raw path | SHA-256 | Scope |
|---|---|---|
| `ENTRY.md` | `9d92bf96f92eebbcd8bc6f7c433eb928179d15a353ef96cf1f312c0670eb09c5` | Inherited published verdict and time bases |
| `SOURCE-GATE.log` | `06550bcbfdbc36e14baf70cee0e5ac9c22ed8c0499772ef31e6e9ccfe7fc5c78` | Clean source HEAD and frozen production/R205/census |
| `SOURCE-CLOSURE.json` | `27f9be9de3b38344046cf795af6a19ab1e9a681fe7a87c5bb82331a9bca18e37` | Transitive textual import audit (527 workspace modules) |
| `PROTECTED-REFERENCES.txt` | `4c62469ad60a90070e6af3f574fa249cc75241d54cbaf96d629ed2bb1c4393ff` | Exact name occurrences in the import closure; no frozen-hole call or deletion alias use |
| `PROOF-GIT.log` | `c81c5c5a637e187529175f306e3c44b7f93854a690eb31b28c9eea090ca4e2c1` | Exact ordered commit/parent chain and binding footers |
| `PROOF-INDEX.json` | `40ee6ec398d3fd0fee7d33629a7f6a1f370ec12c7b03f50437c23277e0f2ae4b` | 45 proof starts, 34 passing source binds and 11 nonpasses |
| `PROOF-PINS-VERIFIED.log` | `023495cb8f7e8f9e4e9d4af54d799248bc96b16a8a4a2d9e27a4a99d752e4cb2` | 34 original proof pins rechecked after incremental D |
| `VALIDATION-PLAN.txt` | `3067553e978e0d0dfac6b1d44c2322e777776d71a0f7b83f3b46409106e19f21` | Exact changed/new plus reverse-transitive dependent closure |
| `VALIDATION-STAGES-PLAN.json` | `183083a0d6f0d4fa1c92c60f02de7702b54770d64981a4e79a56a6e24dba8f8d` | Topological light/heavy guard groups |
| `VALIDATION-STAGES.json` | `a97e19a9032194876f61013c5d84fbd228d54e7a57fd75839b4410782851ad20` | Native times, output pins, receipt pins and memory peaks |
| `INCREMENTAL-VERIFIED.log` | `cf90fd2f7beb5ba96326ca0a7b4aa423d6b7bcc3ff20661b789de7f10eeb4b6e` | D34/34 + quiet seeded package/207 |
| `IMPACT-CONSUMERS.json` | `f72b5e09a47291183f98676da2cefaad37eac044a0f76aac7a6b063de3a1b904` | Pinned declaration-level counts and consumer paths |
| `IMPACT-MAIN-READBACK.txt` | `99deff0eb8f6cb42a4d70826a706f97a17b543f7051f437c9db75b4a1bc03176` | Pinned main source excerpts |

| Validation artifact | SHA-256 | Native interval | Count / guard / max peak / max live-peak sum |
|---|---|---|---|
| `package/dgamma/receipt.json` | `b38379fbaa345a5603e02b56ce4e099779874a0b44e49e22c899af4d568c1439` | 08:05:29.240215–08:05:46.680458 | 207 quiet seeds, zero Building / 18 GiB / 1,029,275,648 B / 1,029,275,648 B |
| `d01-18/result.json` | `f6a428328707752582258ce23cc1777bd912c68775265db88eafced02afe1334` | 08:05:55.885363–08:05:56.676327 | 6/6 / 18 GiB / 226,574,336 B / 226,574,336 B |
| `d02-48/result.json` | `cc77656a5003d3e19f8592bf45f0f1a9f68d7313847657eb6eedf6bc5dbf1794` | 08:06:04.802707–08:06:06.586909 | 4/4 / 48 GiB / 286,818,304 B / 286,818,304 B |
| `d03-18/result.json` | `0b4909473579c881c9f1831f2666116dc488702fad073d0f0fd5d5385e93c673` | 08:06:06.788083–08:06:07.349291 | 1/1 / 18 GiB / 288,571,392 B / 288,571,392 B |
| `d04-48/result.json` | `784f7d06e4b7b33f2f018784587be8bd3537ffbb8bf15d5d5abe7ebcd72bb095` | 08:06:07.570904–08:06:10.790985 | 6/6 / 48 GiB / 303,120,384 B / 303,120,384 B |
| `d05-18/result.json` | `0842e663c1ae5449b3e180eeeae1351a321302061f45db8f648eb27b46079cf6` | 08:06:10.985828–08:06:11.528744 | 1/1 / 18 GiB / 284,983,296 B / 284,983,296 B |
| `d06-48/result.json` | `fd19e8bcaf3b7b5dbca6b61988e1dd4c74e825b8894d409bf9e092fcedf611e6` | 08:06:11.765338–08:10:22.533646 | 16/16 / 48 GiB / 8,816,017,408 B / 8,816,017,408 B |

| Selected checked result | Guarded proof receipt | SHA-256 |
|---|---|---|
| Fixed birth evidence excluded for exact R12 input | `a07-2/CP5L3R18CrossedFixedBirthRejected/receipt.json` | `fe9379710fc8e9c0e32628f99bd52aafca79b577adbd74257fae30852fb79e1a` |
| Bilateral birth evidence at exact R16 identity input | `a11-1/CP5L3R18CrossedIdentityBirthEvidence/receipt.json` | `4555fa7895f18721980dc30e36d4fa139c286626a1424e7079c0fa16aa61e110` |
| Exact identity endpoint alongside positive A premise | `a12-1/CP5L3R18CrossedFixedIdentityControl/receipt.json` | `8a520f45bdc625f5037ad77e5668dc57755619108e29ceda72b03d2346f34d47` |
| Actual identity output on R12 crossed history | `b06-1/CP5L3R18CrossedChosenEndpoint/receipt.json` | `a1cf19453e91f043ce1078f33248d83e981ca36d6c9c9f3ef09c16e233233cd2` |
| A9, R15 schedules, original replay, and exact chosen endpoint | `b07-2/CP5L3R18CrossedChosenWithSchedules/receipt.json` | `b9ee7e6471a65855d58cc70cb1b22238904c9012d826aecb56e5581abaed5b5e` |
| No old CP3 coupling for a chosen result there | `b08-2/CP5L3R18CrossedChosenNotCoupled/receipt.json` | `d867194fd121c220a3842478bb70e55d9d52258d66ae1f984738894d811ef064` |
| Unchanged-row coupling eliminator | `b09-1/CP5L3R18UnchangedGenerationCoupling/receipt.json` | `6fa992cd47dc6ae0152391fece29634a2034fc2c00233d54abb3afa054c771c9` |
| Actual Child1, Child2 and Child3 candidates | `c07-3/CP5L3R18CrossedBirthCandidates/receipt.json` | `3c602dde0f1af9f721707f06e21f40f9d0073c352fc794018b3b5fe5e240bbe5` |
| Checked positive and negative selector readbacks | `c09-1/CP5L3R18CrossedSelectionChecked/receipt.json` | `c61cf273c775de52252785e6255c02c73d11d12ddbfa47604f550f8269259184` |
| Finite raw-claim collision checks | `c13-1/CP5L3R18RawClaimChecks/receipt.json` | `70a4786b7d599c07548d652f7c6bc01372ecc0faddac647f8e8a242cf3aeeed6` |

Nonpasses (no credit): `a04-1`, `a07-1`, `a10-1`, `a10-2`, `b04-1`, `b04-2`, `b07-1`, `b08-1`, `c05-1`, `c07-1`, `c07-2`. No cache-refresh native was needed.

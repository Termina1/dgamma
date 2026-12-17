# R283 receipt index

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/r283/`; paths below are relative to that root. Source base `4dc3fe5cedefd4ba64032580a840e5e94f64e03b`; source HEAD `25f779c389dd0a4e17852be5985b399bcd7001e6`.

## Guarded proof binds (11) and incremental validation (11/11)

Every successful native exited 0 with a sole own `Building`, no Error, and fresh target TTC. Proofs and D were serial under guard/48. Each proof source/TTC SHA pair matches its corresponding D receipt. Max process-tree RSS accounted by the monitor: 28,725,182,464 B (qualified proof), 28,804,939,776 B (D). Longest successful proof and D: 226.441132 s and 222.030753 s. Qualified proof window `2026-12-16T03:19:30.065183+00:00` through `2026-12-16T04:00:52.191580+00:00`; D window `2026-12-16T04:01:47.832980+00:00` through `2026-12-16T04:11:37.294043+00:00`. `FINAL-PLAN.txt` contains exactly the 11 new sources and no older reverse dependents; `FINAL-GROUPS.md` records serial prechecking. Per-attempt monitored queue/native timestamps remain in raw; no inherited recredit, cache refresh, rejected dependency rebuild, target repeat in D, or FULL.

| Unit | Bind | Proof receipt and SHA-256 | D receipt SHA-256 under `FINAL-D/<module>/receipt.json` |
|---|---|---|---|
| `B01-2` | `12c41e205f` | `B01-2/R283StoredPrefix/receipt.json` `37dc2a4d0d90a369f0345bce32cefe33797a3ef554202fa6808ea30068e9f8a5` | `959b00079bb1ed7fed8125e7c3abb062a06443c5457f1518648d722c22996d88` |
| `B02-1` | `42415368be` | `B02-1/R283ReadStoredTerminalOrigin/receipt.json` `61b97490f18dc3f4e0272538e2fa2f122f13e20a1ce41b46a528290730b7fce7` | `8cbf97446d4d4984ed2cfe465130dba251f34062c8102bd2a9ac7c53e55e1011` |
| `B03-2` | `a4fb30115b` | `B03-2/R283JoinNextLeftOrigin/receipt.json` `9952b4ca7c5aef4274c62da925d5f13eda3dfcf450382734b0432bea2701e77b` | `e95c3227d2bd134b302bebb484f2c279e2b6ec503e748e5ead73fba6915f493e` |
| `C01-1` | `d03aa6f7e5` | `C01-1/R283RetainRightSuffix/receipt.json` `5bb9edf156649bfb3d5168ac7680cae845137c39109b5674ab7d1d8187415cb6` | `2c05496b06609674f0a8a86186a6bb9b76d5cbff19292645e1d73b4e5c0a0ebc` |
| `C02-2` | `0b8a0694f7` | `C02-2/R283MovedControlSite/receipt.json` `8169b96fa19816e7c5b773602c67adf8707c86e097b28ac35c6a469d58663f60` | `6171720eca01aa96ddba034f46398f39c67c581726fb49d152aa07451aa55dc2` |
| `C03-1` | `ff5a280aad` | `C03-1/R283ReadMeasuredSlots/receipt.json` `b6fc911a1efdc4b4d93b2b4018a024a3ba0597462cf1a7e8d332801596d9da1c` | `6f7db968b89ac114e42ac9a62dd16ab80d8081899558212ee035cf8d25c96d60` |
| `C04-3` | `4259beac09` | `C04-3/R283MeasuredRun/receipt.json` `5b1f967a096f00e2bdefe3689927c949d710eac85e110ff60c516279a74c0b3f` | `4646f8f30354645991b2b23f5febc65cce1f831602541b36ffdc1b09730b1702` |
| `C05-2` | `685478f769` | `C05-2/R283WalkMeasuredRun/receipt.json` `c5a04772587b2350acf9568c8b31b46570714bb61efa40c67d30221b0ccf99ad` | `2bc90e4e58613f040376dc156c98fb3fbdc81935b8f2e7218d95b0ed6f4e7e7c` |
| `C06-1` | `556008c206` | `C06-1/R283AtMeasuredRightPaper/receipt.json` `19f1119ec294f6908811dc34f937a9b256c525530589cfebc469e7f271bb1143` | `edb78d6af5e385158841fb0e8460977adc249e874623299f27f40a46e645282c` |
| `C07-2` | `f5b6f16354` | `C07-2/R283AuthorityAfterContact/receipt.json` `d00ca4d58c715b20fc00ac02d63a224abe2b1ce84515df75d7bbe0c23b4a78f3` | `8554c46947684ad1940378fb79877067a3dafebf4bb27abe19bec1ae69ef7d30` |
| `C09-1` | `25f779c389` | `C09-1/R283ReadReachedLeftAlias/receipt.json` `d470cc7d7219f15f928d813bfea222fc10c7958eee59fb764b3d2b1af25d02a0` | `0c40677f1a27c7a75eb292c921a5cb19fb11766d4500cf5b2079b26ee4f3ac7f` |

## Rejected proof natives (13; no credit)

| Receipt | SHA-256 | Disposition |
|---|---|---|
| `A01-1/R283AcceptedHistory/receipt.json` | `382830353df0631427a8a4001e0200f5d1d79da41779a85649e8c7fed74f9ec7` | Direct mirrored attempt: timeout, no native stdout. |
| `A01-2/R283AcceptedHistory/receipt.json` | `f18eaa930cec93d40ec8a39437a70cab5fdebc732a54acc0e515f4454ee89551` | Factored transport: undefined `rightInjective`. |
| `A01-3/R283AcceptedHistory/receipt.json` | `1d4b232546c8658d715f34bf255adebd931a1a88411ef2ae476d2f020a97046a` | Nested injection repair: `Refl` could not identify fixed captured `s` and `step`; exhausted, candidate reverted. |
| `B01-1/R283StoredPrefix/receipt.json` | `e7c8f30cd44ce8b5e007b6dd2f76ad4026e22b1363aa95e2bbde44dede8bc509` | Direct stored-prefix proof timed out; same theorem passed with explicit local typed induction in B01-2. |
| `B03-1/R283JoinNextLeftOrigin/receipt.json` | `5b117ee57489549e5871a5ee6c1fbf3688afdd37b6ef89693eb9189b28152c00` | Target-only `Error` despite exit 0: missing defining import of site-plan projection. |
| `C02-1/R283MovedControlSite/receipt.json` | `3095fec2317b9344a3ce805b141269f76ec4403c5aa3313ebacaff77da54a5a0` | Pattern name `tag` collided with the implicit rule-tag index; lexical separation in C02-2. |
| `C04-1/R283MeasuredRun/receipt.json` | `d2c48c3e11656f0be32cd9bd79123189b0844d10a542363e705c5afae14dfaed` | Cannot infer prior/protocol indices on the finished-request constructor. |
| `C04-2/R283MeasuredRun/receipt.json` | `7fb34529fd6f301a496111a766ac7837170d706d628db661577ba35563dcfac4` | Target-only `Error` despite exit 0: missing activation-kind defining import in the refusal type. |
| `C05-1/R283WalkMeasuredRun/receipt.json` | `49ee60587b2b39e671a24fb63d7d9f76160ad3cf1c9c3b3042e4618b799ff7c3` | Missing defining map import while checking the exact map equation. |
| `C07-1/R283AuthorityAfterContact/receipt.json` | `ea8efe111567477dd34801f861a7c24ff65f95c93f643b687d05028652ea07e7` | Target-only `Error` despite exit 0: missing reached-success defining import in dispatch result. |
| `C08-1/R283ReadMeasuredEnd/receipt.json` | `db338430aff3fc4e52a47c393aaa815951f8d6f58b301ee9504618ff6d9975b3` | Terminal numeric readback timed out, no native stdout. |
| `C08-2/R283ReadMeasuredEnd/receipt.json` | `2d36831a2e6c3ba5934163388a998a7dd051704c5e099ebdf7b9b50d048092a5` | Stuck implicit word length at the empty arm. |
| `C08-3/R283ReadMeasuredEnd/receipt.json` | `fd38a64e40923fe381780595dc5af2ad3cd67f3bce7389e12e96c544dbd97fa5` | Forced nonempty word index did not unify with a pattern variable; exhausted, candidate reverted. |

## Seeded package and gate

- Separate seeded `--package`, guard/18: exit 0, zero `Building`, empty stdout/stderr, 207 unchanged seed source/TTC pins, 16.985766 s, max 1,031,028,736 B. `FINAL-PKG/dgamma/receipt.json` `6311948690c2f79426328f01d1bd77cffb335aa72e65b8ad5641b4d4740a6ad1`.
- `verify.py --since 4dc3fe5cedefd4ba64032580a840e5e94f64e03b FINAL-PKG FINAL-D` reported `INCREMENTAL OK 11 + package/207`.
- `gate.py main 4dc3fe5c --others-live`: lane path scope/index agreement, freeze, census `[1,2,0,0,0,1,0]` and the tracked/index clean status pass; no compiler candidates at sample. Substantive ownership is reviewed separately. Source-range `git diff --check` passed.

```text
e5387b5b972118d49b64f268f2113967b6cf9b8d4ce922d85e8fa3e3b0a045a7  ACCEPTED-R282.md
5bf90a88fc92de61bd7a32472cfa5b360798bf1a8d84bb19f73982eef8495dff  R282-P2.md
000b36f15476a2eb75a15300abb0e4bc23879bb53f4aacfbf45d25d69643ff1a  A01-EXHAUSTED.md
20df6b7e525b6c0a92ddd107f97106d5c33c446759635c4a923d7e9297796cc3  C08-EXHAUSTED.md
36dc00120f9dd01a94d15ce5beb31af1c212ae702646a3cda5cb9db783f9c0e5  NEXT-GENERAL.md
8b298ecd9f726fd3c2c3ac5cfad4c14cbd01105cfd62bc5939b16ce2dc25bb1e  PROOF-INVENTORY.json
3923b4ebe217c688d20ab7a7f887b390342e3a7685f7aaf3280dc54fb0cb307e  SOURCE-PATHS.txt
60ec699116351ff35884d764d810937e03360d9d254974c56e619f248bc4b650  FINAL-PLAN.txt
84d0e4e8d5b5d39b4e5db09168ca9ea7f15fe4159a86d032022439588c24d79d  FINAL-GROUPS.md
0d7c389ec31cd95879ef63353832de019a878d732d53d1c53e54ca60d82c77cc  FINAL-D/result.json
8eb356cccee868e6b4743d06b41c4de1a2f17bfd213e16d43108bd7e34f0f0a5  FINAL-PKG/result.json
7fdc7cfaa8e48f061eeaf8abd79bcee0fd6a0ffb09509ee9210dd37f3679ecfe  FINAL-VERIFY.log
5ffdbd56499bb1c793ec7f1b37bb030927439427241ba7ac78ae9deee74f470d  FINAL-GIT-GATE.log
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  FINAL-DIFF-CHECK.log
```

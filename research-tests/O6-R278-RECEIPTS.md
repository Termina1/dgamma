# R278 — proof and incremental receipt index (2026-12-16 UTC)

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/r278/`. Base `e21b6314be75d2074a23aaed5d6e2770e4db767c`; source `bca577c15d3911ad2db40d536c2e9d60602665b4`; tree `a98ae1074cf10d1c5929c7968dacc6da244d40a7`. Full-index source diff SHA-256 `0db3d819a894df9b1c63e3244d6fa64d868d9617e690700c563ec71d488b4c77` (`FINAL-SOURCE.diff.raw`).

- **Proofs:** 58 monitor-owned serial starts, 42 guards and binds (A7/B17/C18, 1,888 added source lines), 16 native rejects. First actual start `00:07:14.343919`, last end `00:44:36.341850`, proof peak 4,615,110,656 B (`B04-1`). `FINAL-PROOF-INVENTORY.json` pins every proof receipt, candidate, streams, RSS, dispatcher log and guarded source commit. Each successful attempt has a fresh bind log. The early A02-1 bind request stopped in the verifier's `result.passed` assertion before touching Git; A02-2 used its own log.
- **Native rejects (zero credit):** A01-1/A02-1/A03-1/A06-1 missing direct defining imports; A08-1/2 historical assembled-final conversion (parked, not inequality). B06-1 opaque historical site-start conversion (parked 1/3; higher-level route not retried); B08-1/B16-1/B17-1 missing direct defining imports. C02-1/C07-1/C09-1/C15-1 missing direct defining imports; C11-1 could not refine the fixed edge when destructing its aligned proof (use literal singleton split); C13-1 required explicit lookup type arguments and its defining import. A03-1 and C15-1 exited 0 with Error and were correctly rejected. No timeout, dependency rebuild, V refresh, interrupted or exhausted micro-unit. Any heavy monitor wait is recorded by the monitor output and actual native timestamps; no lock/window or attribution of another lane's work.

## Incremental validation

| Output | Credited | Native interval UTC | Recorded max live peak sum (bytes) |
|---|---:|---|---:|
| `FINAL-PACKAGE` | 207 seeds, zero Building | `2026-12-16T00:45:33.535674+00:00` – `2026-12-16T00:45:50.643095+00:00` | 1,031,028,736 |
| `FINAL-D01` | 4/4 | `2026-12-16T00:46:05.255239+00:00` – `2026-12-16T00:46:05.753856+00:00` | 275,726,336 |
| `FINAL-D02` | 4/4 | `2026-12-16T00:46:27.748025+00:00` – `2026-12-16T00:46:29.338250+00:00` | 6,050,938,880 |
| `FINAL-D03` | 4/4 | `2026-12-16T00:46:45.633607+00:00` – `2026-12-16T00:46:47.316166+00:00` | 6,895,239,168 |
| `FINAL-D04` | 3/3 | `2026-12-16T00:46:58.893913+00:00` – `2026-12-16T00:47:00.628157+00:00` | 8,862,826,496 |
| `FINAL-D05` | 27/27 | `2026-12-16T00:47:12.789381+00:00` – `2026-12-16T00:48:51.886965+00:00` | 4,570,677,248 |

`FINAL-D-PREFLIGHT.log` establishes the exact invalidation closure (42 new targets, no historical reverse dependents), pairwise import independence of D01–D04, and serial guard-48 order in D05. The separate seeded package had zero Building and did not re-elaborate `CP4SupportSolution`. All 42 validation source/TTC pins match the corresponding proof receipt; `FINAL-PROOF-VERIFY.log` rechecked them after validation. `FINAL-VERIFY.log` ends in `INCREMENTAL OK 42 + package/207`. Source and post-validation gates confirmed production identity to `452420c73c59a6af2d204cafa6e722b3a0fff995`, exact R205 baseline SHA-256 `79f806ae3bf19782a6b57c80a296bd3b0f1d97371bb0878ecea9f9e724629420`, six protected modules, three spans, four verbatim holes and census `[1,2,0,0,0,1,0]`. Only the historical three untracked paths were observed. No FULL, repeated valid D, or claimed new production compilation.

```text
615b67cfc390a4fb06286edc42ba781eacbc9461bd56e471cbab3f4f0e38994d START
0db2a576b568d46e868ba099ff100dc04205baa2a483e87e08bd4c8aae5d9363 SCOPE-RULINGS.md
3a16b3a7aa5d8acd8349843f3aee3fc14726ff30ca2850010a20af1dba3c062e A08-PARKED.md
04ee1b4ad6cab16c60b05f7f2ac07a4b38303761c6d1fc893e2a238932b6b3e3 B06-OPACITY.md
55c055bf0d84df269d7dbeb33875f6a5e7b79f2428d400bb4a5402fc335bfaa7 PRIOR-SOURCE-INDEX.txt
0db3d819a894df9b1c63e3244d6fa64d868d9617e690700c563ec71d488b4c77 FINAL-SOURCE.diff.raw
022916021e793fc3dbdc3a1f4bab45d6f67f02197133daac166ae1b16aed8eb5 FINAL-GIT-SOURCE.gate.log
be2e32d3e1928a8e2f24a91a3e259898bcee8a1066c9adfdc729bbf7c061fc9f FINAL-GIT-POSTVALIDATION.gate.log
cd70d8570b17a350d1680c4aa95df1fa4db01860537b5a145a08975a5b67a701 FINAL-D-PLAN.txt
2509ef63ba34078a827235cd77fcc0004bdd682eb4f6ece8f8606d288efa7cee FINAL-D-PREFLIGHT.log
d1eb56753441517ea6ff2e80d5fdd27f129f719197877c5ed2021188d804a26c FINAL-D-GROUPS.json
a29eef509e18d2ceb5b2e255051e71e0b5b875dc8a3ea0762965d812315289a1 FINAL-PROOF-INVENTORY.json
2ec6d2d9f7a271319df350863336a4766da154cbb757f6261b352a19b778e707 FINAL-VALIDATION-INVENTORY.json
8e9764606883a76e051b0ae5cc90965b81edcd5660fd0211b4fd4b6c7e48ba64 FINAL-PROOF-VERIFY.log
f2d233a1ea68f637a3b9f8ca37c07807d3a6f1e565492bc38cbe376fcff59f17 FINAL-VERIFY.log
1d5ce92fb3a7d9e88c4b8e6aa8110b34f1e50396cef828d715ec3065e80ad774 FINAL-PACKAGE/result.json
f8930ad419c09cf655aecbb9a8dab98aa3416b9f960b7e475823e080b85f40ef FINAL-D01/result.json
ade294256f8facf160e7838d45e044d0d20ede7ee0233e04f86d53c89fc684c3 FINAL-D02/result.json
6df849be451b684b1ab250713991f90f37d1c72c385c1f8e223c38e11af99163 FINAL-D03/result.json
1d4a931172d7a51b9620f551c03bfd190ddc8e5e714643517d958e278fed296e FINAL-D04/result.json
6d48bafb48788f8a90a59499cb4696d903379a6aa222de5079cbd77b054943fb FINAL-D05/result.json
```

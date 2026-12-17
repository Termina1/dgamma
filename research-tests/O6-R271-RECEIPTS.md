# R271 — proof and incremental receipt index (2026-12-15 UTC)

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/r271/`; base `00d65973e4e50713643e8b66f079aa42dbe206f5`, source `f1d86e98baa75bc0324dfd0abb12225ee6b09de8`, tree `eb34e861a1005a99a93a1d4170cae9a7d00ac159`.

- **Proofs:** 48 serial natives, 43 verified source bindings and five nonpasses. First start `2026-12-15T19:50:12.583762+00:00`, last end `2026-12-15T20:16:24.607855+00:00`, max sampled/terminal peak 10,572,513,280 B. The proof inventory pins the receipts, source/TTC and log hashes; each candidate and its binding (if any) remain in RAW.
- **Native nonpasses:** A11-1 missing direct ledger imports, B07-1/2 missing direct coverage/slot imports, B09-1 missing direct `Data.Nat` plus explicit hit, C19-1 missing direct native-word imports (exit 0 with `Error`, not qualified). All corrected within budget. No exhausted seam, cache-refresh V, or incidental dependency rebuild. A C06 verify read before any receipt existed did not bind or launch a native; the existing C06-1 invocation later passed and was bound once.

| Validation output | Credited / launched | Native interval UTC | Max live peak sum (bytes) |
|---|---:|---|---:|
| `FINAL-PACKAGE` | 207 seeds, zero Building | `2026-12-15T20:17:10.882959+00:00` – `2026-12-15T20:17:28.654094+00:00` | 1,031,012,352 |
| `FINAL-D01-18` | 7/7 | `2026-12-15T20:17:52.917502+00:00` – `2026-12-15T20:17:57.396765+00:00` | 9,624,207,360 |
| `FINAL-D02-18` | 3/3 | `2026-12-15T20:18:14.332960+00:00` – `2026-12-15T20:18:18.282694+00:00` | 9,620,602,880 |
| `FINAL-D03-48` | 33/33 | `2026-12-15T20:19:26.484720+00:00` – `2026-12-15T20:21:08.052053+00:00` | 10,572,496,896 |

`FINAL-D-PLAN.txt` contains the exact closure: 43 new targets and no pre-existing reverse dependents. The 10 light targets ran in two topological batches (7 and 3, at most four live import-independent); all 33 guard-48 targets ran serially. Predispatch logs bind each actual argv target list and guard/jobs to the grouping and the separately resolved `--plan`; after dispatch all 43 guard assignments, log contracts and source/TTC pins match their proof receipts. No misdispatch, repeated valid D or FULL. Live peak sum includes terminal wait4 readings. Separate quiet package used only the 207 seed modules, with no `Building`.

```text
4374ad02d45ac9653d0792aaf97ac9d432082763aced6d8d6149c6d162f923cf START.md
4b68c2d20f39acfadcabb45366b879ba65692176b776d3f0705acd3883171a15 R270-REVIEW-P2.md
7d230f08968d4dd3461c1eb183a35d1ce814e214d359496a83689d70c963d16a SOURCE-STATIC.txt
5d091f14aa66cc66ac2efed4af7d87b18dfaba61f6d970d37afef09a011a050f FINAL-GIT-SOURCE.gate.log
1a46d9eba305f3ab0d12a689dba0b1efa1d5bf7ff5bbb057e105df3db1bc5f1d FINAL-GIT-POSTVALIDATION.gate.log
7e284141c706c6b4c1740f36559c34962082d0490253446e6e65212327357061 FINAL-D-PLAN.txt
a5cba250a744b30698af93179c198c473ae400d0564cbf2bb94e999daf2a9e47 FINAL-D-GROUPS.json
68f03c4ce6642728ce94566008821877c3e0044f331543f5953277b7785f21f2 FINAL-PROOF-INVENTORY.json
0ec2487e340846b05f2febbc6645c31516767cb767b8c4123aa1dd49c5c443a6 FINAL-VALIDATION-INVENTORY.json
b20374f3a94143b472bc2f23f51a1bcd8a98bcedc8e61175daf3c69b6340d5d3 FINAL-PROOF-VERIFY.log
c2e32c90c40fab53f587e1220aca351f5ba957ffb6fbac9cefd75b7d0ca05f91 FINAL-VERIFY.log
88603638d925d31a58f96ddd7c451ae551453f3e2c68cabf20f485dbbd69c2bb FINAL-PACKAGE/result.json
46d88307979674eb4c46c07f2aa4bbee8b798f290fd7314c695bf1cede7c7dda FINAL-D01-18/result.json
d7e803dd691cb1961ea1faf5dd271a83b2c90766fd3b2cfd1a71945242e2c2f9 FINAL-D02-18/result.json
a26a7007e6a203918527102730957d09b107cd8b9fb3f1ddad466c9f7886e573 FINAL-D03-48/result.json
fcde646e63c7c854a6f30a35690843d8a6d74bbffce4d8d6dca5eeda69caa3e1 FINAL-D01-18.preflight
73ee47a19e5475176b602b0c033855c58aed152f4c13b397bd71e2e3dea4b98e FINAL-D02-18.preflight
90097d5de77445dc4b6532d3a0a6a0f8dc6030ff941c26c9570535d2ab5860a6 FINAL-D03-48.preflight
```

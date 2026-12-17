# L2R68 — receipt index

Work-relative paths. `proof-index.json` enumerates 55 paid starts, 33 guarded source binds and 22 nonpasses. `source-blob-index.tsv` maps each bound source to exact parent, commit, blob, source/TTC hashes and receipt. `validation-index.json` pins all validation targets and all 207 package seeds. No credit for any failed or interrupted native. All 33 successful proof TTC hashes match D.

| Batch | Targets | Jobs | Guard GiB | Own Building | Peak RSS (B) | Max live peaks (B) | Last end UTC |
|---|---:|---:|---:|---:|---:|---:|---|
| `d-package` | 1 | 1 | 18 | 0 | 252,329,984 | 252,329,984 | `2026-12-15T08:20:01.417874+00:00` |
| `d-01-light` | 9 | 4 | 18 | 9 | 1,549,074,432 | 1,549,074,432 | `2026-12-15T08:20:03.669505+00:00` |
| `d-02-heavy` | 2 | 1 | 48 | 2 | 1,282,506,752 | 1,282,506,752 | `2026-12-15T08:20:05.511803+00:00` |
| `d-03-heavy` | 1 | 1 | 48 | 1 | 1,415,643,136 | 1,415,643,136 | `2026-12-15T08:20:06.779790+00:00` |
| `d-04-heavy` | 6 | 1 | 48 | 6 | 5,604,835,328 | 5,604,835,328 | `2026-12-15T08:21:22.939197+00:00` |
| `d-05-heavy` | 6 | 1 | 48 | 6 | 6,525,992,960 | 6,525,992,960 | `2026-12-15T08:23:43.833539+00:00` |
| `d-06-heavy` | 5 | 1 | 48 | 5 | 20,069,236,736 | 20,069,236,736 | `2026-12-15T08:27:15.673836+00:00` |
| `d-07-heavy` | 4 | 1 | 48 | 4 | 7,250,051,072 | 7,250,051,072 | `2026-12-15T08:29:23.290456+00:00` |

## Exact evidence pins

- `dgamma-raw/l2r68/entry.txt` — `520b5f624c29dbc3b6a58a018a020030cd74d4641a6372fbded645f9bc77159e`
- `dgamma-raw/l2r68/prior-review.txt` — `fb90570008f6024c89bec5f5c7a9cf0f527bef0de2bb7a75f8ff5d8fdef12daa`
- `dgamma-raw/l2r68/source-standstill.txt` — `43d15540007feeb5e1e7adf57dbc894f5d9b7e65348c61d26c3f6d314027ff55`
- `dgamma-raw/l2r68/A04-STOP.md` — `95534e57c37f728eb24546aa951cf55e2498c23648fda5ff3dec8da19a2ae36e`
- `dgamma-raw/l2r68/C06-PARK.md` — `917d503b9a79670b12b9cfd9118b2191944a707682340b21e1375dec91b256d4`
- `dgamma-raw/l2r68/C10-PARK.md` — `1455b08f07847f21050842e5c438bb2c1810dc5334aa8ced393f3239d91f688e`
- `dgamma-raw/l2r68/proof-index.json` — `71de7cf6a0cf95b808e562d14bd733f040060730642c593e54aec4ce04328c1b`
- `dgamma-raw/l2r68/source-blob-index.tsv` — `c820496ab312a89bdbcc7f23079bf5dbe682f0e057fc778c472b56011f97b239`
- `dgamma-raw/l2r68/final-source-gate.log` — `56c3b2066b4518861a82509f3b00e28dfa71bcc0ba1267a96bd25ff2e04bc390`
- `dgamma-raw/l2r68/final-source-gate-others-live.log` — `2ca5af809c7f11391046cf828395d5c896a915f73e000cd02492662452bc1189`
- `dgamma-raw/l2r68/validation.plan.txt` — `ee04a459ac4e6bed0aa83c0db6b6b73a75d990b7258b448fc9121abe44cd2377`
- `dgamma-raw/l2r68/validation-batches.json` — `fbb9cfe6b803ff1efd2d84de0fc59d2332c35d05b3beb9f832c6d998a82062ec`
- `dgamma-raw/l2r68/validation-index.json` — `5b3fbccac55ebbd43d30430b090effbe899f34f4632c608a9fb0231d17e58079`
- `dgamma-raw/l2r68/evidence-summary.json` — `7cf756f8f10a31ad536a503e7f00cde744dee9de1d6ed2edc389a6e97e43bbea`
- `dgamma-raw/l2r68/incremental.verify.log` — `3cd59b36ada4f2aa96f59db513fd88aab74e987be80896e173baa64e36f0cffb`
- `dgamma-raw/l2r68/d-package/dgamma/receipt.json` — `82e01eaa7fb0043c2bcfafa6a11747a1ee1ae900ab89bb20a239182572c894d6`

The first source gate read the frozen/census invariants but stopped at its no-compilers assertion because a MAIN native was in flight. The immediate `--others-live` gate passed on the same clean lane source, with only MAIN listed; no lane process was signalled. All monitor invocations were detached, serial for proof and 48 GiB validation; the light DAG scheduler admitted only import-independent live targets. Heavy-slot waits are in the monitor logs, not lock files. Native stdout/stderr, spawn records, RSS traces and monitor batch results are retained.

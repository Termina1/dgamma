# L3R12 — receipt index

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/l3r12/`. All intervals are UTC. Each individual receipt pins source, TTC (or seed set), stdout/stderr, exit and peak. The incremental verification log pins all D and package receipt hashes.

| Raw path | SHA-256 | Scope |
|---|---|---|
| `START.md` | `b28ed13211f84ec017215548af89b8373387cb3744cc9917ceaec67398c515f7` | Prior acceptance and clean published seal; local start 02:02:33Z |
| `start-gate.log` | `dbd18f77fff2c7ca1275e736a76e7efe22abf99881959ef63a053e01445ad340` | Clean HEAD/tracking, production, R205 and census before proof |
| `AUTHORIZATIONS.md` | `8c841cd82a540e52b8915c70a39ef2678c1d12d224fcf55d8d9cb7ce23bdd6f6` | Two nonterminal house rulings; bounded by receipts |
| `B01-STOP.md` | `432f04dd88e2f231523017e12805155d529711fe347692587f1568426714c5fd` | Exhausted simultaneous dependent patterns, three charged diagnostics, reverted |
| `C13-PARKED.md` | `1224a7c070c6a9f9669f8c8a1b501062d2e7ae9d8a4b96c9fb5ac133231e99a7` | Proof-producing external projection parked at 2/3, reverted |
| `l3r12-proof-index.json` | `51c11f35d0f17d0c78775e25cb440d8f4838b6ffac0cce5532323811de6fce09` | 63 paid starts, 50 bound commits and 13 nonpasses; source, streams, RSS and exact parent/commit links. All accepted proof TTC hashes remain current after D. |
| `l3r12-proof-git-readback.log` | `7f71b599a52f39ec057cac89ac99c552316e38a41a96ce62db99f3d97510cefc` | Bulk ordered proof-commit, parent, path and receipt readback |
| `l3r12-proof-current-verified.log` | `5b06ccdda3ff696b2fe7cee313e60df4788e07003e9aec37bd52983680ad48c4` | All 50 proof receipts verified before the final D phase |
| `l3r12-source-gate.log` | `0f91940d4e1c7bec1e9468129de4f7a5e967bbbc1136563ff7b4bbb322c9a229` | Clean source, unchanged production, six hashes/three spans/four holes and census |
| `l3r12-validation-plan.txt` | `1d51897aed24069b988ddedd0c217d3ef9b351ea4a913d6dac28f703660ac234` | Changed sources and all transitive dependents since `3b54a09` |
| `l3r12-validation-stages.json` | `7a2904f6b964a5174087f1fe60b0251b49d9ffc5c20dc22535d1d17baab91d60` | Light-before-heavy topological guard split; monitor enforces import independence of simultaneous D |
| `l3r12-incremental-verified.log` | `de4c8e41ec4ae268701d88d9304194d4c8b3c07a4372b96f1dbeceac419c1762` | Complete fresh D50/50 plus distinct quiet seeded package/207 |

| Validation artifact | SHA-256 | Native interval (UTC) | Count / guard / max peak / max live-peak sum |
|---|---|---|---|
| `l3r12-package/dgamma/receipt.json` | `ec1ac2ef2089b23ea203a8220e1f17c47c7a383c856ec0904ec90bcf96ced32f` | 2026-12-15T02:51:20.179695+00:00–2026-12-15T02:51:37.813503+00:00 | 207 quiet seeds, zero Building / 18 GiB / 1,029,275,648 B / 1,029,275,648 B |
| `l3r12-d-00-g18/result.json` | `08f5690e039fb561496db8e8d6343fd5b9a9f59360ba2ca302ac50d061491d10` | 2026-12-15T02:51:45.578854+00:00–2026-12-15T02:51:51.140281+00:00 | 39/39 / 18 GiB / 310,460,416 B / 899,661,824 B |
| `l3r12-d-01-g48/result.json` | `fb3dc7912e733ca1c637855132f3313a6d1d48723b1118a6cb05679ab12a25c9` | 2026-12-15T02:51:57.256404+00:00–2026-12-15T02:52:57.697772+00:00 | 11/11 / 48 GiB / 2,393,047,040 B / 2,393,047,040 B |

Proof natives: 2026-12-15T02:03:53.502089+00:00–2026-12-15T02:50:37.718049+00:00. Max accepted native peak 2,335,031,296 B. Nonpasses: nine exit-1 diagnostics, two exit-0 diagnostics with Error, two bounded timeouts. No rejected dependency rebuild, V refresh, or historical FULL; no credit for any nonpass.

```text
INCREMENTAL OK 50 + package/207 3b54a09bc239fcc865f88150d2d52c31650d54da 2b8534feac13568a6bcbeb322d32b246249a3cae
```

# R274 — proof and incremental receipt index (2026-12-15 UTC)

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/r274/`; base `aa5b1655037b7782bda340a73bc501455e40f36b`, source `5209955753d1cca6d053c1e0d09022aa71601b17`, tree `9c6ce0c581244fde256b230e07f46ce4c7214aa1`.

- **Proofs:** 48 serial native checks, 31 guarded bindings (A4/B15/C12; 1484 lines), 17 nonpasses. First start `21:54:04.733497`, last end `22:26:17.770772`; max peak 21,892,399,104 B (B05, guard 48). The proof inventory pins each receipt, candidate, source/TTC (where emitted), stdout/stderr, RSS samples, parent and passing guarded commit. All passing pins were rechecked after D.
- **Native nonpasses:** A01-1 dependent pair binder syntax, A01-2 direct `Data.List.Elem` import; A04-1 explicit state value family, A04-2 direct finite-append import. B02-1 Nat equality contradiction import/orientation, B02-2 erased equality congruence supplied by explicit lambda; B04-1 plus-successor orientation; B07-1 generalize fixed-head membership before elimination; B13-1 split nested Either for coverage. C02-1/-2 `justInjective` defining import; C04-1 and C05-1 explicit `Fired` endpoints; C07-1 eta-expand the two clauses to equal arity; C10-1 qualify shadowed interval body projection; C11-1/-2 direct dependent Coeffects and residual-history imports/refinement. All corrected within budget, none exhausted, no dependency rebuild or cache refresh V. `BOOKKEEPING.md` separately records compiler-free launch/bind refusals; no extra native credit.

| Validation output | Credited / launched | Native interval UTC | Recorded max live peak sum (bytes) |
|---|---:|---|---:|
| `FINAL-PACKAGE` | 207 seeds, zero Building | `22:27:23.603910` – `22:27:40.814131` | 1,031,028,736 |
| `FINAL-D01-18` | 2/2 | `22:27:50.738459` – `22:27:51.126496` | 226,574,336 |
| `FINAL-D02-18` | 2/2 | `22:28:25.953982` – `22:28:26.257407` | 226,574,336 |
| `FINAL-D03-18` | 2/2 | `22:28:53.563132` – `22:28:53.942713` | 226,574,336 |
| `FINAL-D04-48` | 25/25 | `22:29:09.147618` – `22:31:11.520805` | 21,892,399,104 |

`FINAL-D-PLAN.txt` contains the exact incremental closure (31 new modules, no pre-existing reverse dependents). `FINAL-D-PREFLIGHT.log` proves the exact guards by passing proof receipts, pairwise transitive independence of each light group, the assigned partition and whole topological order. Each light group used the four-job cap, D04 ran serially. D source/TTC pins match the corresponding proof for every module. Validation targets had their source modification times restored. No FULL, no repeat of valid D, and no CP4SupportSolution re-elaboration. Per-native ownership follows the supplied monitor's constructed identity and the sole own `Building` line (no Building at all for the separate package).

```text
411ccc3a03f7c902cb47779b214b35cd7c82951c0a98da7e07e659585e4c9320 START.md
ea4e78b82a52d642fc69551d6767224736634ba5834c3747696cbba56890c272 BOOKKEEPING.md
51cf7fd64eba8be2ecdf18e372a043132ab579d85a73d86ad082ba5556c9f2de NEXT-LEAD.md
f1514215b40834b31119f5ef4066d65c83402688d8dda5553bd18feb66808869 FINAL-GIT-SOURCE.gate.log
27b6c9e6ec7597e4ce08b09428d122758e63b00bcb6eeb36cf4173440ae7f5a5 FINAL-GIT-POSTVALIDATION.gate.log
8832ecf031bea2736cf12d21a7765d516df7d24a6df9f421dbee7e63d97b494a FINAL-D-PLAN.txt
5141628d624daf8355149fef1a741890bca2f1a9db8233639070d6371d759b90 FINAL-D-PREFLIGHT.log
515a76e397a8c22fc16081aa44f7bb768fcbaaa09ff4a0e8ae72c8aa52894940 FINAL-PROOF-INVENTORY.json
28930425dae792c0be5fcc6248c69b158d95da40fe2c153fa120091e10c413e8 FINAL-VALIDATION-INVENTORY.json
2bab4ec63672ff049fb1203c16933a27c02f023f0bcf5e88ec6b165c2b65c4f0 FINAL-PROOF-VERIFY.log
229497ee8702c8f3a49e5541070ac1ff1d9d7e0d7b84620161bba9770434e534 FINAL-VERIFY.log
db4e308e3a7c0709bf31fe9e97f1d50a8ba62b01d2ca80e0e941079224d9adb3 FINAL-PACKAGE/result.json
16934d0cc4d87ddf0c431d0930e97e7c0cd1e1cfc0d958e607864bbe3d2d593e FINAL-D01-18/result.json
fe47e0ee0192c564fe2135a91cf2056afd9e1e467d24658a413089e4665162f2 FINAL-D02-18/result.json
3e6604547b66efde1b40741074729459bd252d6da457eb45de11e0abdd7a5e86 FINAL-D03-18/result.json
ad61a15446cae2f7265cc3f9ce3730ea62c28152e294becfc9e0a2feef00fc64 FINAL-D04-48/result.json
```

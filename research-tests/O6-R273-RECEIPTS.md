# R273 — proof and incremental receipt index (2026-12-15 UTC)

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/r273/`; base `84afda433a0dfa9a0d4855ec016bf27162f2ba9b`, source `fcb1e62630d186c610f0bc55cab17dfd64aa06c2`, tree `727b00dd1f33ac47b2a08c7d99f661242495976f`.

- **Proofs:** 51 serial natives, 42 guarded source bindings (A9/B7/C26; 1600 added lines), nine nonpasses. First start `2026-12-15T21:11:07.606670+00:00`, last end `2026-12-15T21:43:12.670533+00:00`, max peak 9,627,975,680 B. Each binding has its own preserved stdout. The proof inventory pins receipt, candidate, source/TTC, stdout/stderr, RSS samples, parent and guarded commit. All passing proof pins rechecked after D.
- **Native nonpasses:** A02-1 reserved `prefix`; A07-1 direct crossed-width import (exit zero but Error); A09-1 direct dependent residue/terminal imports; B02-1 explicit `Fired` endpoints; C08-1 direct defining origin import; C11-1 and C25-1 direct `Coeffects.lookupBinding` import; C15-1 cut constructor not exposed during native-word inversion; C22-1 refine constructor indices rather than bind the whole dependent tail. All bounded and corrected, none exhausted, no dependency rebuild or cache refresh V.
- **Compiler-free bookkeeping:** First D preflight stopped before any dispatch on the exact guard-set assertion (A03 missing from the list of initial light proofs). Fresh preflight records both A03 and C02's 18 GiB proof runs (both 9.62 GB actual) and upclassifies both to 48 GiB for D. See `FINAL-PREFLIGHT-NOTE.md`. No validator start was lost or repeated. R272 P2 handled by no-clobber unique bind logs; the inherited R272 B06 bind was not repeated or edited.

| Validation output | Credited / launched | Native interval UTC | Max live peak sum (bytes) |
|---|---:|---|---:|
| `FINAL-PACKAGE` | 207 seeds, zero Building | `21:44:32.181830` – `21:44:49.206928` | 1,031,012,352 |
| `FINAL-D01-18` | 3/3 | `21:45:16.564388` – `21:45:17.052283` | 299,614,208 |
| `FINAL-D02-18` | 2/2 | `21:45:25.875919` – `21:45:26.455711` | 316,276,736 |
| `FINAL-D03-48` | 37/37 | `21:45:34.134242` – `21:47:24.294663` | 9,627,975,680 |

`FINAL-D-PLAN.txt` contains the exact incremental closure (42 new modules, no pre-existing reverse dependents). Each light group is pairwise import-independent and used the four-job cap; D03 ran serially. The preflight proves exact target/guard partition and topological ordering. Postvalidation pins match proof source/TTC for every credited module and record the actual guard and sole own `Building`. No FULL, no repeat of valid D, no CP4SupportSolution re-elaboration. All D and proof verifies use the supplied monitor and receipt verifier only.

```text
bceb8e51bc071aa357b81ffec41ec952b8a45c0ccc0f4083942bcf1c8b2cecf4 entry.log
5e4df3b782d49d5575931cb36f7251cbb46f3c241ece0b79627cab970549eba5 R272-P2-NOTE.md
ac3f0c4bc8d6f4d19039d2f5f41b595bdf9b7ed207484eb91504b1a790ebc6fd FINAL-PREFLIGHT-NOTE.md
0b407fc10a17f828fcf1002409bf457c0d0798f567ff7044b9039ccab2e26047 FINAL-GIT-SOURCE.gate.log
afa88cfb88232c475bfb33d1651d7e3451aeeaa716c443e5de45d8c9ffb2301c FINAL-GIT-POSTVALIDATION.gate.log
0a965d8b48d916a09e3da913f665e2a81688068e445b7641979cf7f079b29a5c FINAL-D-PLAN.txt
22f66d7d72074c55ed1adf8b9d35fee4361a155134eee6ab21a7c74f045ca23a FINAL-D-PREFLIGHT-2.log
22d669a1d6248c7b8f8266b7d6b3b4e323629ec06ece424f11d1c15d642e7351 FINAL-PROOF-INVENTORY.json
9d4e79edba889267afc55bf667065cd2f2d0d1027c6e77a6d7e903ccb813a21c FINAL-VALIDATION-INVENTORY.json
d306d0fd5de141d1c15767dcc1b18c7f5218614480d45b610f2f921b7e252c1f FINAL-PROOF-VERIFY.log
5885063bf19b48ae17897662b33dee37aa4df9d9ee8c256240238e499ebd8425 FINAL-VERIFY.log
8ef685ba0cb78f1ddb793a57879c6ae5750042cf60bf9720d12ab1ae5ee42548 FINAL-PACKAGE/result.json
f0549a6d64fcdc2a894ef9ff6a0442213e7083e1dbd56f12d5385a2878760cc3 FINAL-D01-18/result.json
62f834e2ac54a0585cf1a894e6151b1c20ec7e519c1b1e9dace4dc246c53932a FINAL-D02-18/result.json
4ee96aa3627df93028a2b1b88251847fd0562bdd04416e009cf6881423216656 FINAL-D03-48/result.json
```

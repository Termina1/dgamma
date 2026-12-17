# R272 — proof and incremental receipt index (2026-12-15 UTC)

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/r272/`; base `e4f0281a36a31fc6b07730bd259e4b9fc5c183d4`, source `6d9d6131f9e8615d34951534509077a348853cef`, tree `238239089754ca44ddd7accffa923c9709b51b96`.

- **Proofs:** 43 serial natives, 33 verified source bindings and ten nonpasses. First start `2026-12-15T20:26:50.635341+00:00`, last end `2026-12-15T21:00:44.467735+00:00`, max sampled/terminal peak 10,572,513,280 B. The proof inventory pins source/TTC and both log hashes. Failed natives and candidate source copies remain in RAW.
- **Native nonpasses:** A02-1 equality elimination name; A05-1 direct crossed-width import; A06-1 located-bound defining import; A09-1 direct head import and A09-2 arity of dependent branch; B02-1 orientation of successor arithmetic; B08-1 empty-occurrence coverage; B13-1 rigid source-body index (abstracted in the local observer before applying to the exact read); C05-1 reserved binder name; C10-1 direct ribbon-word import. The exit-zero/Error A05-1 and C10-1 are uncredited. All were corrected within budget. No exhaustion or cache-refresh V. No dependency rebuild in credited runs.
- **Compiler-free bookkeeping:** B06-1 bound once as `c8238ea7b1eb0f52b4016c03f608c4ec3193dd24`. A redundant bind invocation failed the HEAD/parent gate after the receipt read and overwrote the first bind stdout; the commit's receipt hash and exact parent are preserved in `B06-1.commit-observed` and the proof inventory. No second commit or native. B10's prelaunch Python-path typo did not start Idris; only B10-1 ran. Failed-result binder reads did not bind or launch a native. An early package-completion read was before `result.json` existed; the one package invocation completed and alone was credited.

| Validation output | Credited / launched | Native interval UTC | Max live peak sum (bytes) |
|---|---:|---|---:|
| `FINAL-PACKAGE` | 207 seeds, zero Building | `2026-12-15T21:01:33.753605+00:00` – `2026-12-15T21:01:50.757192+00:00` | 1,031,012,352 |
| `FINAL-D01-18` | 2/2 | `2026-12-15T21:02:06.347977+00:00` – `2026-12-15T21:02:06.794799+00:00` | 308,412,416 |
| `FINAL-D02-48` | 31/31 | `2026-12-15T21:02:27.933867+00:00` – `2026-12-15T21:04:26.078397+00:00` | 10,572,480,512 |

`FINAL-D-PLAN.txt` contains the exact incremental closure (33 new modules, no pre-existing reverse dependents). The two light targets are import-independent and ran with a four-job cap. All 31 guard-48 targets ran serially. The preflights compare the exact target lists/guards/jobs to the resolved plan before launch. The post-dispatch verifier and inventory match every credited D source/TTC pin to its proof receipt and the declared guard. Live peak sums include terminal wait4 readings. No repeated valid D, FULL, or CP4SupportSolution re-elaboration.

```text
0f580076ec798449e4e13f5c8b1a3be2e372e7f1d637c62c82e5654564665191 entry.txt
41691de1bd83114aaac063224bcb006bb2381d055411a15c83e785de1d7901f2 SOURCE-STATIC.txt
0932b4dd498cc8d5ccb46526ac309bd1c360d7b077067449342d321ecabc5fe5 B06-BIND-NOTE.md
bc679ab9dd43b422219ea3d1726e5fff543d56223d91b5d4279fa4253da263a0 B06-1.commit-observed
c7b08ee1f1dec07b786bb8e828e6a17424ba164fefe1c4a92b07381c80c598ee B10-PRELAUNCH-NOTE.md
594c214f3e58379a2422e89032a3334dc5507274dc22c1d0bca15c9cda535350 FINAL-GIT-SOURCE.gate.log
5d5d6aa1dec1401a8c88c16747283b3c9b2404f15cc61410c16b321092f6aee9 FINAL-GIT-POSTVALIDATION.gate.log
7041637b4e06ceac2ec0cb1b92d2dce83acb503874d4813b69375ec8d2b0f3c9 FINAL-D-PLAN.txt
416d1c9a74e3055c4fd50aec862df63f0cc3745e2d08e844016904f75be40ec8 FINAL-PROOF-INVENTORY.json
be4a11cb9bed607abed0cf3d59438ee238ad3958c6f8ffe32fa1357f1482ace4 FINAL-VALIDATION-INVENTORY.json
f59e68cd129082d4f4c10cac7bf4c0ded02c20a17d53e27ceb811bfee9ff0698 FINAL-PROOF-VERIFY.log
f2c14e0537e472dfe6256af3e2a47c5bae5569f51a4957a40da031b09f07c545 FINAL-VERIFY.log
ee9e8be00b43ee43ff1c3f6e516f4556a3ae6df767e65be3118b7635b53d345f FINAL-D01-18.preflight
b7fbe11c9e103c4cf02c508514d5ae604579ce5945b95d4971545329a292d0de FINAL-D02-48.preflight
b4c15e1e0b30ea2b09e5bc229cc289a7f79893ae739676079eef4bcecc47b098 FINAL-PACKAGE/result.json
b9cf8435bdbaeabce5450489dbf65c7ed241c5e573c24d7e78eeca5471ab58e9 FINAL-D01-18/result.json
75f701b434145b0512547c7317821d70275b759d9ed8abdc73a18e51de7653d6 FINAL-D02-48/result.json
```

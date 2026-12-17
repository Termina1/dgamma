# R260 — proof and incremental receipt index (2026-12-15 UTC)

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/r260/`. Base `f4f2b595fba9f61e9d43dc87b70a4cea3982a8da`; source `51c59d05135965ec40584c09dd180b8ebf6ded46`, tree `798b690d3dd4f8250e1b07e7b37804552829dd21`.

- **Proofs:** 23 serial monitor natives; 19 guarded binds (A6/7, B4/5, C9/11). `FINAL-PROOF-INVENTORY.json` pins all candidates and native receipts, including streams, timing/RSS, source/TTC for passes and the guarded source commit. First native started 12:19:05.154982, last ended 12:33:21.600088. Peak proof RSS 9,624,027,136 B. C05's monitor recorded a wait for another heavy monitor before starting its own native, with no cross-lane signalling or shared lock.
- **Rejects:** three exit 1 and one exit 0 with compiler Error (C07-1); A06-1, C02-1 and C07-1 needed direct imports; B01-1 needed an explicit reconstruction of the aligned transition instead of a unifying LHS binder. Each affected micro passed on attempt 2. None credited, no exhaustion, timeout, dependency rebuild/cache-refresh or RSS stop.
- **Separate package:** 207 original seeds, zero `Building`, peak 1,030,995,968 B, 12:34:03.140081–12:34:22.190810.
- **Incremental D:** 19/19 exact changed/reverse-import closure. D01 (6) light, up to 4 pairwise import-independent validators with dependency ordering; D02 (13) declared-heavy, serial. One own `Building`, no Error, exit 0 and fresh TTC on each. All source/TTC hashes match their guarded proof bindings. D peak 9,624,027,136 B; maximum recorded live peak sum 16,408,150,016 B. D ran 12:34:33.911233–12:35:38.647036. No FULL, repeated D, forbidden rebuild, or signal to another lane. The final source-tree gate recorded only the historical 3 untracked paths, production/R205 pins, census `[1,2,0,0,0,1,0]`, and no compiler candidates.

```text
040da576df97378fc3f3fdba02d1046cff6cbd57a854b4d8b8f92ecddf6e260e  prior-verdict.md
f15332ab180e25b75d0b2e696edafbc4073bb4949c80430585fe63f210cf0459  FINAL-GIT-SOURCE.gate.log
bf62d1c6e9aad5f2e280ab5bc3540a0654a21296806eb66b284b68a2abc4c279  FINAL-PROOF-INVENTORY.json
ed28f07e413f35252623d5e0f4e2409b37a62479439bddfac84f41de3c36c398  FINAL-VALIDATION-INVENTORY.json
532d1a4ea7710ede7eae495c0b76dddf4cc561cf7a57c9e0e4261459f52208ff  FINAL-D-PLAN.txt
bce7f3812e5f60e22d195735a987e697c1b16b95cb0a503f5f029d87f4b3a042  FINAL-D01-paths.txt
44bfad21ab534b71f742feb967a5d661c94fec862c8857208009a460e72ffef4  FINAL-D02-paths.txt
44ffdb2a068b7854208718d35b412eff1070ef0f9d95d0eaff9bf2fc97321578  FINAL-PACKAGE/result.json
233f4ef55481f1bd64db2a2676608f0dc72bcb80b5d7b7b8fc1209d03d1c3bf0  FINAL-PACKAGE/dgamma/receipt.json
30f18259e00bda7ac0d0666b8477e977cb2d02456d49b4bf0dad33a50d5faa10  FINAL-D01-18/result.json
835e7e040bd6a8d91587329fe747e02ee868ccb9047da75c40c30fc6139a6ee4  FINAL-D02-48/result.json
ed8cd8cf75088b208d033d100ffdc198d43cc932813b1fe8ac66f92fa7b59ce1  FINAL-INCREMENTAL.verify.log
bb18588422af56f3af6b7ca5965aa1b50366ab7c02af62b0e3eeb204828a7922  A06-1/R260LicenseBegin/receipt.json
325f19de5229ff6687c2d877a3834e83342695795d1fb5f8336eb417d27ecd94  B01-1/R260AlignedAdvanceDomain/receipt.json
c5655f2c2927bf5a4032a78050a5cca0486ddb59de33e2423b4ada83b1cd876b  C02-1/R260HeadFromMeasured/receipt.json
4e33a1508a6bcf78286f050a887834aab1e26fe2c090d48e4bc3b14ebd76f71b  C07-1/R260LicensedTail/receipt.json
```

```text
INCREMENTAL OK 19 + package/207 f4f2b595fba9f61e9d43dc87b70a4cea3982a8da 51c59d05135965ec40584c09dd180b8ebf6ded46
```

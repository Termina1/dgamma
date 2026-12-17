# R262 — proof and incremental receipt index (2026-12-15 UTC)

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/r262/`. Base `1b1bc7a1e205d465db46907a1d8ff7ebb97b583b`; source `a1e892169aa0742f696c5e49d07f28114ae799d3`, tree `2c25c7f02044a822fb6814852dfe0f47105e4c3e`.

- **Proofs:** 31 serial monitor natives; 23 guarded binds (A6/8, B8/11, C9/12). `FINAL-PROOF-INVENTORY.json` pins all candidates and native receipts, including stream/timing/RSS data, source/TTC for passes and the guarded source commit. First native started 13:07:04.414664, last ended 13:24:27.341375. Peak proof RSS 10,572,611,584 B. C06-1 recorded an older-heavy-monitor wait before its own start at 13:22:00.028523; no other-lane signalling or lock.
- **Rejects:** all 8 exit 1. A01 reserved identifier; A04 Nat equality direction; B02 implicit states needed on the indexed constructor; B03 simultaneous-pattern coverage; B06 projected-edge index not refined by the head pattern; C02 missing direct lifecycle-observer import; C06 dependent-pair family implicit; C08 missing direct cursor import in assembly. Each passed on attempt 2. No timeout, RSS stop, dependency rebuild/cache-refresh or exhaustion. Rejects are compiler evidence, not mathematical refutations.
- **Separate package:** 207 original seeds, zero `Building`, peak 1,031,012,352 B, 13:24:45.744505–13:25:02.914093.
- **Incremental D:** 23/23 actual changed/reverse-import closure. D01 (16) light, up to 4 pairwise import-independent validators with dependency ordering; D02 (7) declared-heavy, serial. D ran 13:25:11.655107–13:25:48.077701. One own `Building`, no Error, exit 0 and fresh TTC per target; every source/TTC SHA matched its guarded proof bind. D peak and maximum live peak sum 10,570,350,592 B. No FULL, repeated D, forbidden rebuild or migration. The final source-tree gate recorded only the historical 3 untracked paths, production/R205 pins, census `[1,2,0,0,0,1,0]`, and no compiler candidates.

```text
1e6bcaf2375bea20318bacd3a2aca234222cf4f00c19b96b5b2479b294f01b85  entry.txt
777da27e37eea5e447e84990e164f26a68e37832ecdcb2bf481ff2e2fade4c2b  FINAL-GIT-SOURCE.gate.log
66fe1163f19ea4e4a0f870ef1565149948c62d63fcf78c233a4ec8f08e6d71a7  FINAL-PROOF-INVENTORY.json
5ddafc98889316203b04178995eb977d8eb1e47544960f6e0bef1230fac54fe0  FINAL-VALIDATION-INVENTORY.json
ae79ed48683616dbb2cd273b9a4f3ac6c586acf83bd73f5295fa822c802ca601  FINAL-D-PLAN.txt
d05a9bbb3cd3f317b1013dc6914eaa33e10530473a4c2cf9825fc5ea91f48c09  FINAL-D01-paths.txt
47157dabc79985313a723545316ee9dd709b52deb3bc83dd9e001339291e8ed4  FINAL-D02-paths.txt
b05cb30ac7e5d375dfefbb53c95f8754333107b9a5196cc2c27943afb700931f  FINAL-PACKAGE/result.json
4e1da8e0940f3954792f4fc4202c5ada222ebca54b957fc35ae5f6a0d084003d  FINAL-PACKAGE/dgamma/receipt.json
f28dea6c01ec3280e48254b9a48ea0e23340467d3b8841243f6475cb2f2cdb15  FINAL-D01-18/result.json
5bbfe8c1f9e7ac5b2202cc2795bc7c549c904d780ecc4546c0aad2ef60df7540  FINAL-D02-48/result.json
16e0015ddb9ebb4b955813974377a296ded9a749c14f8036394419fc3541687c  FINAL-INCREMENTAL.verify.log
40a2aa09f3ac7db9cca15dd072b0158e277f38c417cf6a1de3ccdd67e7dc669c  A01-1/R262HeadAtCut/receipt.json
410b1887f53bed487f536939c341da72f60049167700b112d85fba2d52f5190f  A04-1/R262ConsumeTargetWord/receipt.json
25ebf15ddd9aded7d08b21c5f35443be4849e3acfae1bdcbacf5be50c6d566d0  B02-1/R262ActivationBody/receipt.json
e0b45ce2ae53d54cfb1fe6b2ac51f45023362193b915e4740fee7a95ac581be6  B03-1/R262CheckActivationBody/receipt.json
04e30c2ea61d4be37ce7ca8df1c3a64f22bebca2ccd046aa9f2dac57457d459e  B06-1/R262ReadTargetRoot/receipt.json
cce01e177b85293ee036d2650af8ec7888fbffd1ae8d92332b6e232dd4a1b285  C02-1/R262ExteriorViolation/receipt.json
44192d95290b62145972e54f70a97097bd8f6e8abffe6fdced4d2c407341431c  C06-1/R262BuildRestrictedBlock/receipt.json
ddae0baaf8291b50928bfbc492d9d1f39163be42e054457aa446408fe8639e85  C08-1/R262ReachRestrictedBlock/receipt.json
```

```text
INCREMENTAL OK 23 + package/207 1b1bc7a1e205d465db46907a1d8ff7ebb97b583b a1e892169aa0742f696c5e49d07f28114ae799d3
```

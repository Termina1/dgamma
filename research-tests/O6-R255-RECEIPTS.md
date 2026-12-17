# R255 — proof and incremental receipt index (2026-12-15 UTC)

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/r255/`. Base `dfeaabbf429d67f0f9f86cbd93ae292d678bf4a5`; source `909ea9b6b8d6a18e700a708b089a88b22f6c8587`, tree `3d746abc2ef2f1c5a665b76b03a92af65901e289`.

- **Proofs:** 34 serial monitor-spawned checks, 25 bindings (A 1/3, B 13/14, C 11/17). Five exit-1 diagnostics plus four exit-0 own-target Errors received no credit. A01 parked/reverted; no RSS or native timeout, dependency rebuild, or V. `FINAL-PROOF-INVENTORY.json` records actual cases, source, caches, stdout/stderr, native times and bind/receipt hashes. First start `08:26:04.907563Z`, last end `08:55:44.981945Z`, max sampled proof RSS 11,989,663,744 B.
- **Separate package:** 207 original seeds, zero `Building`, peak 1,031,028,736 B; completed `08:56:50.464235Z`.
- **Incremental D:** 25/25, all and only the invalidation closure, no historical reverse dependents. D01: nine light targets, up to four pairwise import-independent. D02–D06: sixteen declared-heavy targets, one at a time; periods waiting for older monitors occur before native start and are visible in the batch logs. D05's first foreground wait expired while the monitor waited; the same detached monitor finished with an ordinary successful native and was collected before D06; no relaunch or duplicated target. Every D had one own `Building`, no Error, exit 0, and a fresh TTC; source and TTC SHAs match guarded proof pins. Maximum native peak and peak live sum 16,105,963,520 B; last end `09:07:54.164061Z`. No FULL, repeated D, forbidden rebuild, or signal to another lane.

```text
f19c2ffb58702c3615a59023b082c328e2629282f7459011848f841ff0b8aae4  START.md
bfa8f336b1b79d2709f09440bdd06901c6a859047aac52ce694681331cd54f31  R254-REVIEW-READ.md
1911d665eeafe8db26f1ac052c90c9445a93f0aa6126212159ed214ef869561b  R254-P2.md
206474b87af477f98bc240e19cb2a0087fcc18f919c6a3add068fe7645298674  A01-VISIBILITY.md
7881a0f023b9da86810950e40ab6d8aec8934c88cf08f3be271f6716d8f02717  A01-1/R255LegacyCoreMarked/receipt.json
b973d5cff5730a9f2159bf12d4bf2bae290b5737d1ea2c7e8435a30aa7c6dcf3  FINAL-GIT-SOURCE.gate.log
9c7ac94fdfb3610ea528d7e6597e18d18bfa36b8cfff8b3c22e9a2e14c78c982  FINAL-PROOF-INVENTORY.json
7b7a14af2247e1c68af81e6482e6598a46257b2632cac321bd8621b322aa482b  FINAL-D-PLAN.txt
912e2a2b133ae5e4b7d9b59cad3ee036b85e6790d2e48da39285c8f55e427199  FINAL-D-BATCHES.json
befebd1d207c4c7eac5cc695ff8f3ee69d0b236578c10a5ff16ce7399a5f819f  FINAL-STATS.json
ca5d23e39faf612f3163e48e5a8b80c148c59c67bf8079d9e1f57ad68cda277f  FINAL-PACKAGE/result.json
9fdbf0d09251cae085617a6260d77100ef51c2e8ae23a3698c8ee1d862eadee7  FINAL-PACKAGE/dgamma/receipt.json
ebd610b70a09892d7e5443015d6b0464e3eaf80836b2fba51249932cf1e56454  FINAL-D05-48.log
cd01d779e9e60b855f0fac658d0f4d89a89d0dd2534f2a298bedb7a64e14f16e  FINAL-INCREMENTAL.verify.log
c2a0241ecb77e0e36d72c1bc53bd8819879ba852a89a8a8276e7969988d3271c  FINAL-D01-18/result.json
606d5b0350a1d63c843768684e7e35f22f70649dcd2c3a0d4ceb82c93bd1166f  FINAL-D02-48/result.json
3bb1311693c03e730099e9489c74e2c29a40cbf65213d010851fd2d44a52f2c0  FINAL-D03-48/result.json
9b3e08c0ff3b1d570e9654e7719972208ff682178081259651cc261ea514b4eb  FINAL-D04-48/result.json
7961fd67d8c6c7eeab80513c5dbb8b803ae04c1ea4f4579a66599f0e028acc2e  FINAL-D05-48/result.json
8c91e0f40e520688c5f3ff5cb756fbad0a1ce52a4faca5b19e0762c5263743e9  FINAL-D06-48/result.json
```

```text
INCREMENTAL OK 25 + package/207 dfeaabbf429d67f0f9f86cbd93ae292d678bf4a5 909ea9b6b8d6a18e700a708b089a88b22f6c8587
```

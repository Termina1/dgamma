# R265 — proof and incremental receipt index (2026-12-15 UTC)

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/r265/`. Base `cc695643831e7c0faa724140faad5459a72b2996`; source `bf76539592504c49aa72d85ad1c0b5b3d95f0bf8`, tree `1462fa201e9a10940fe9562f21fa1f85e66ba64b`.

- **Proofs:** 59 serial monitor natives; 47 guarded bindings in 47 new modules, 1878 lines (A15/22, B17/22, C15/15). `FINAL-PROOF-INVENTORY.json` pins every attempted candidate and its native receipt, streams and RSS, plus guarded commit and source/TTC pins for passes. First native started 14:29:56.563893; last ended 15:14:54.440661; peak 10,570,366,976 B. `B03-1, B07-1, B09-1, B16-2, C06-1, C08-1` logged machine-wide heavy-slot waits; these are not native overlaps or rejects.
- **Rejects:** 12 uncredited, including B10-1 exit 0 with a real missing-import `Error`. A01-1/2/3 (forced empty index, unavailable LTE helper, missing direct Metatheory) exhausted, fully reverted. A06-1/2 were indexed alignment pattern mismatches; A06-3 checked using an all-indices-open tail eliminator and the observed split. Other single rejects were direct-definition imports. Two attempted verifications of failed receipts were refused before binding. No timeout, RSS stop, dependency rebuild, or cache refresh.
- **Seeded package:** 207 original seeds, zero `Building`, peak 1,031,012,352 B, 15:15:26.553319–15:15:43.463172.
- **Incremental D:** 47/47 exact changed and reverse-import closure, no historical reverse dependents. D01 (14 light) 15:16:03.440785–15:16:11.046017, up to 4 pairwise import-independent validators, maximum sampled live peak sum 21,413,822,464 B. D02 (33 declared-heavy serial) 15:17:08.040699–15:18:52.277590, max 10,570,121,216 B. Every target exited 0 with one own `Building`, no Error, fresh TTC and monitor-restored target date; all source/TTC hashes match proof binds. No FULL, repeated D, forbidden rebuild, or migration. The final source-tree gate recorded only the historical 3 untracked paths, production/R205 pins, census `[1,2,0,0,0,1,0]`, and no compiler candidates.

```text
91fca095b8632ddd38ac44c020faf4a424996e48d2be091c62b0692302754ac0 entry.md
d248b9d9829ada32385e9e53036576a42ee7f43986d2d98bb2c125bd8ed8bef1 A01-exhaustion.md
91c476ef400defe0a4dd81b50a4352f12a5a85411fc00eca57bdcfd6836412ee FINAL-GIT-SOURCE.gate.log
a3478d8ee04af082c3e8e906b3ae989061bbe5770e01beb4689fa5b04005ca03 FINAL-PROOF-INVENTORY.json
f0c215c2756ab1499e476949c6555316de1c31a8e84150b46fbd93642b67d96f FINAL-VALIDATION-INVENTORY.json
ccb750784c6b4dc192db60d6b8d4d94af1759dec52c8240bca7f053da81d3c8b FINAL-D-PLAN.txt
29f373ca01bc8005731e3f09598a4cb89db806d92577e4a677123aacceb2a5dc FINAL-D01-paths.txt
d574dbaf680f297eeea3a9a9cd1436baf43239e08723df2ac03fb942621bb7f1 FINAL-D02-paths.txt
52eeeacf7491bd988861096454aeb7881b5cc8832fa7822caccb0316f801875f FINAL-PACKAGE/result.json
0f374ec99e69e867e0c19f4d06676bcb235745cb40945b161b4b2f4476d38d27 FINAL-PACKAGE/dgamma/receipt.json
b678081118e81f769f5cae57f37dc071f785fa000b39a2954bbb6a8540df5d49 FINAL-D01-18/result.json
b362dc4d288c04dfec8bf3d22cad0e67a10702dd5499384cc9d62e68521b5956 FINAL-D02-48/result.json
6de18eadb83572acbdce4a7342016aaf1211c0fbcdd952b108082848ac183768 FINAL-INCREMENTAL.verify.log
0f756f75e115a95243cc81ac61c7b5a7e0984487baad2ae54e16a6a99327bf89 A01-1/R265ReadResidualHead/receipt.json
8d8bb54463556072afe917b70a53475e71114d57874cfccfa57e05bb5e2c4c62 A01-2/R265ReadResidualHead/receipt.json
c8ec2ba87a0eed2b769cc1badc17c730b010cbe1a9843934d1208984cbb510d5 A01-3/R265ReadResidualHead/receipt.json
9ac65b7baec192ee4b5f459749d442717dc6321b3291df340e5321694eebac37 A03-1/R265ActiveAt/receipt.json
10283d530fbc754ff2526a651a7f5e973895cff3ed5370c87d7bdd16178147db A06-1/R265PrefixFinishActive/receipt.json
2b07f4d999f2d5b8a2ba1543bb2412969d249fddb21accc54c9758683fcb2dfc A06-2/R265PrefixFinishActive/receipt.json
e979d05cc5f9f89d3ef1897b74f73e9bb06577775d0e2a01f15c23e49e979e0b A11-1/R265ClassifyCoreHead/receipt.json
a4a9300bd448f87dd9cfe8afd7d716a853e2c77ad4310538c5fdf5465448fa00 B05-1/R265ControlPresent/receipt.json
67c172900d1366b3584629842c3d5c4bf740631f31d49192b6a0b13332873c1e B09-1/R265ControlBeforeRoot/receipt.json
546e9c731fbf961a081f27e4d1291df47f5554cf226bf71a46cbe4c05dc8fabc B10-1/R265GuardFailure/receipt.json
88e19ec8d1435b2729a103ca33517b13b481a5686a456716b7824dafa0de7d29 B12-1/R265ControlPermit/receipt.json
95c36e4c350266deb267b9332f1b9df7d7b8e8a4858c77fb9cc9283b22396b79 B16-1/R265JudgeLocatedNeighbor/receipt.json
```

```text
INCREMENTAL OK 47 + package/207 cc695643831e7c0faa724140faad5459a72b2996 bf76539592504c49aa72d85ad1c0b5b3d95f0bf8
```

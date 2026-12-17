# R257 — proof and incremental receipt index (2026-12-15 UTC)

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/r257/`. Base `7a56b0a53f110e436c46fe76b8954a4268b8feea`; source `1c059ea3a16272be91c6f445a4423c1ee8598d0b`, tree `2a057a1f6a75a94f3b374487ac7079a33134ec59`.

- **Proofs:** 60 serial monitor natives, 43 bindings (A 9/11, B 12/18, C 22/31), 17 rejects: nine exit 0 with compiler errors, seven exit 1, and B03-2 timed out (exit −9). B03-3 succeeded by abstract witness consumption. C07 replaced generic `all` with a head-first observation before successful induction. All retries stayed within their own budgets; no unchanged dependency rebuild, V, RSS rejection or parked/exhausted seam resumed. `FINAL-PROOF-INVENTORY.json` pins all starts, receipt and bind hashes, source, TTC, stdout/stderr and measurements. First native started `2026-12-15T09:52:17.154216+00:00`, last ended `2026-12-15T10:34:00.875680+00:00`; max proof RSS 6,260,686,848 B.
- **Separate package:** 207 original seeds, zero `Building`, peak 1,030,995,968 B; completed `2026-12-15T10:34:47.177939+00:00`.
- **Incremental D:** 43/43 exact closure. D01: 14 light targets, scheduler up to four pairwise transitively import-independent. D02: 29 declared-heavy targets, checked serially. Every D had one own `Building`, no Error, exit 0 and a fresh TTC; source/TTC pins match the guarded proofs. Maximum native peak 6,260,686,848 B; maximum live peak sum 11,122,491,392 B. Last ended `2026-12-15T10:37:05.351072+00:00`. No FULL, repeated D, forbidden rebuild, or signal to another lane.

```text
772b51054490a4115342e71dee47e01434226fa4c08b079031e45a75ad548e5b  start.md
1f0037df4a5066edd262660fab3744a1eca0a59708c2a12a503ca443a63b79ff  R256-REVIEW-P2.md
678e43c1590da19f50c52817d96914e780d554c9291419e96a1b114977f3d8b2  FINAL-GIT-SOURCE.gate.log
05852babd3f625ae690d8c57942145c4224c82ce74d157def659cabb783cba9d  FINAL-PROOF-INVENTORY.json
b23e85d2f029331bf3cf57c2c4c672c8ca3bcfc01d36524de9945bb0669d3bc2  FINAL-STATS.json
b2185ee7b63b4c83db26fcc7b97021ba5d3da979d1a3859071f395ec1901f707  FINAL-D-PLAN.txt
e37862c4eca0a5de7e7c03f29960067713c7a21507e177f08a2fece211b65e57  FINAL-D-BATCHES.json
5acb7c49b9083f9bec51ab56b209f32b849e78eec331feebf7072bf665e91ef4  FINAL-VALIDATION-INVENTORY.json
bbac4cba3829c2ed42c4fc937d339bea8e239d93d5137ce36e5755cbc6a49719  FINAL-PACKAGE/result.json
7739e2cb56a0c76e758ebadae78fc5aab31a31f7344306b3db1b09ca8cd06aaa  FINAL-PACKAGE/dgamma/receipt.json
69cb3679f5d50a9f1df44af63cef5550305d97531994067e336ebec452e091d3  FINAL-D01-18/result.json
d294596ca3f6029d11960ac1c47b02284995eb11940a9689fa0d137389b9b15c  FINAL-D02-48/result.json
174b0459eacd3c0ab969cbc4875a8c4a94cb6d3e4237df2201fbbabf8d84060f  FINAL-INCREMENTAL.verify.log
59e6c1f4d60bd28aae0763a5fc633e84af8059c5c5e4bbf2fd012a6fd2dc4c9d  A02-1/R257SemanticCanonicalChoice/receipt.json
6b735b1182534bf3d45a18dd92ddd303ab79beb4cef1ae944263ab9c82af956d  A08-1/R257SemanticCanonicalSuccess/receipt.json
43d5b38c439b58423f938c6b38407cf881558146c538bd4fba5b90ae2a231a8c  B02-1/R257LegacySingletonSemanticRight/receipt.json
1cd65ae46ae22bffa2279460885fea2208e7610eefc4781d5670c40e31e2f2bd  B03-1/R257R251SemanticSuccess/receipt.json
42b5a2b5b22101966818032113eb281a4484cccb73912b1ab860fd1341e748ba  B03-2/R257R251SemanticSuccess/receipt.json
6ddc571426ae4cfbc407b09447a521583c6c15e63b1edac912b7a30dcda51a6f  B06-1/R257R251SemanticRouteExact/receipt.json
cff039a3d3828b1ae6dc66837b31ed357a06d191b693a311eaefecc51e4997c1  B06-2/R257R251SemanticRouteExact/receipt.json
bb49c70f4b8ec8b57966b7394a6f8534666f2b1ee80d67cbb092b01057da9fe9  B10-1/R257R251SemanticChildSupported/receipt.json
68abd097b9044e02e4a2844e69d06aaccb9036dd2e98c15ca12c1298bc9baf70  C01-1/R257RouteEligibility/receipt.json
3db7f77b4228e6efca9ef17cfc80124630489cb3417729ee7e817737a796f32d  C02-1/R257CertifyEligibleRoute/receipt.json
65b781045f5d116234b0850f75d777e3e1ca6a62a3e4512ea854da3416012107  C07-1/R257InteriorCutCompatible/receipt.json
5049509830f3549cd6075a64d6ac41f5c421e7db284a9c54f7948b69b5601e7e  C07-2/R257InteriorCutCompatible/receipt.json
fa52e29f883728e8abb9eb9e8200d84b90be75f18f1b3d17f26c96d43fe1348d  C09-1/R257LocatedPrefixWord/receipt.json
7b1d233ae576f36be934145e74595097121643934405d953fa9d6ed40b663795  C11-1/R257LateRootFourRejectsPlacement/receipt.json
f35bb11b70e2d57e6fc22e4c94cb44859443d45a719590512b0431960a0b8c33  C11-2/R257LateRootFourRejectsPlacement/receipt.json
1a5465a2285695a99e05133fe7ef2783c0e9cf25b7b654b4d617e1df62d2b6d7  C13-1/R257TripleReachedPlacementBlocked/receipt.json
bf545202ce4e8d22d88db20acd73d4eecb8f30c6faee1f98e34ceb6d3db41702  C17-1/R257TripleEligible/receipt.json
```

```text
INCREMENTAL OK 43 + package/207 7a56b0a53f110e436c46fe76b8954a4268b8feea 1c059ea3a16272be91c6f445a4423c1ee8598d0b
```

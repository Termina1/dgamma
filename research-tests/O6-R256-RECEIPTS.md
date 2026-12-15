# R256 — proof and incremental receipt index (2026-12-15 UTC)

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/r256/`. Base `9a8f6b88e12784e4f6b31b750fa63ab1a79cb069`; source `ffe8c41213afe2d1bbc11d5c7df5688e86760430`, tree `052d42b557adc9e3ccb43c19112b07ae07731c8b`.

- **Proofs:** 47 serial monitor-spawned checks, 41 bindings (A 15/16, B 10/12, C 16/19). Six exit-1 diagnostics: A06-1 reserved identifier, B06-1/B07-1/C15-1 missing direct imports, C11-1/2 coverage (parked/reverted). No RSS/timeout, dependency rebuild, or V. `FINAL-PROOF-INVENTORY.json` records actual cases, source, caches, stdout/stderr, native times and bind/receipt hashes. First start `2026-12-15T09:14:57.131602+00:00`, last end `2026-12-15T09:43:04.394831+00:00`, maximum proof peak 4,935,286,784 B.
- **Separate package:** 207 original seeds, zero `Building`, peak 1,031,012,352 B; completed `2026-12-15T09:43:53.963703+00:00`.
- **Incremental D:** 41/41, exactly the changed and reverse-import closure, no historical reverse dependents. D01: 21 light targets, up to four pairwise transitively import-independent. D02: 20 declared-heavy targets, one at a time. Every D had one own `Building`, no Error, exit 0 and a fresh TTC; source and TTC SHAs match guarded proof pins. Maximum native peak 4,698,079,232 B; maximum live peak sum 11,198,070,784 B; last end `2026-12-15T09:45:32.756210+00:00`. No FULL, repeated D, forbidden rebuild, or signal to another lane.

```text
fba75035b806e35f7068fc4ea70dd52880dd1d2f95314fa74510dd617b653978  START.md
771b0d5b7312f2131a8a67caa7024b45c813fbe59c57e8ebca1defb4028b7913  C11-COVERAGE.md
9ffce53cf0b5619f6017a38d59522d6f9e870156733f583beb520a6c8e3f2811  FINAL-GIT-SOURCE.gate.log
5abec73d1082d5cb49111cf3f045349b84711c8812e26d31bd1ef2ec7af30f7b  FINAL-PROOF-INVENTORY.json
13b152a4210ca4edfd62aaf60660feec40713cca41449801b02bc8cb1f967e1a  FINAL-STATS.json
8cccc952a7e24bfcdf84ed5f250de2f0e03025d7e5c59b275ea8720baf9eb3f3  FINAL-D-PLAN.txt
3cd7a2acd6528394c785b65b5fc6aad7aee3a964c6fc5e9adf3e75cdbfeff785  FINAL-D-BATCHES.json
9081611ca997230fbff7f0b1fddb34d2d75cdb985bb4c58ede403565c6b5348b  FINAL-VALIDATION-INVENTORY.json
9abeb853fe851d768d05ffd179cf1429b4d22ca81d6cd207be7257476a8dd0c1  FINAL-PACKAGE/result.json
e3c08d7184bd9ea2056f91f1d25ffbc93746e61574ea3bf79aa0b13f9fb3bb9d  FINAL-PACKAGE/dgamma/receipt.json
b28981feaf7ea4d552215e57bbafc4b1d7cbc77a97b3d601bb021f132490fdad  FINAL-D01-18/result.json
c331d53f19d6b0899629a71c57cb05470791bc986c5fc6bd68221dc538938f20  FINAL-D02-48/result.json
f06d6a540b8588678a216b8bc0a1670e05713355821946dad230221dc2fe599b  FINAL-INCREMENTAL.verify.log
d20cb873c090a95a072a3e8af6ea6158a5e18bccde26b9983aaf02b682369d82  A06-1/R256SplitLegacyAppend/receipt.json
1b5b89062a5954da0a898521e1ddaec64476939880a7a9aef91d9fb90569cad6  B06-1/R256SelectSemanticExact/receipt.json
9f8c1061b57a8e93c33d7ecba549ef077dc9db73f3ee2687b0645c0d7cec141b  B07-1/R256SelectBodyBlocked/receipt.json
47432797289bf13cfd734f56f7a4e4e998afdc2ea33ceb8031e88aade6e14f9e  C11-1/R256TripleOutputCount/receipt.json
195baac7e7059880b1b67236ad9e778e6aa8660ba5651971f787d9a7064cf707  C11-2/R256TripleOutputCount/receipt.json
e95bdb4f0de6677fe0a07a7362f5e6e2053f6b6ceeddd57d7d44aef082ee22cd  C15-1/R256ObservedTripleWindows/receipt.json
```

```text
INCREMENTAL OK 41 + package/207 9a8f6b88e12784e4f6b31b750fa63ab1a79cb069 ffe8c41213afe2d1bbc11d5c7df5688e86760430
```

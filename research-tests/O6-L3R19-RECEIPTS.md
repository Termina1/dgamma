# L3R19 — receipt index

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/l3r19/`. All intervals UTC (2026-12-15).
Source interval `ce120b4ffb16cd3682f415152e1a8c0123e2c9b6` → `d9c9ebe0b724255ea33da85aaee0d10c3f9d0dcb`.
Proof native interval `2026-12-15T08:19:39.645752+00:00`–`2026-12-15T08:58:26.086834+00:00`; largest proof peak 12,749,242,368 B. Proof natives serial.
Passing receipts pin target source, TTC (or seed set), stdout/stderr, exit and peak. Nonpasses remain in place without credit. Monitor logs retain any declared-heavy waits.

| Raw path | SHA-256 | Scope |
|---|---|---|
| `entry.md` | `ba6579e1922128a78f222ea01a579b40b330aea5e48eec0c113d25fa739cffdb` | Inherited verdict, seal, entry times and local tracking |
| `R18-REVIEW-ADDENDUM.md` | `97f491e1eccf07398a0e1c8f11d50da128d854f8cb4f75e0063f37db5b71d25c` | Additive disposition of two R18 P2s |
| `SOURCE-GATE.log` | `22d638094eb3417755f22f7509d2b12aa0a7e3056afa8b533ac69d3d7d3aae9c` | Clean source HEAD and frozen production/R205/census |
| `SOURCE-CLOSURE.json` | `752e128393d9019a6aadc60db8b3a55e8daf4619561a6fb86618a43ec050bcf3` | Textual import-closed audit (529 modules) |
| `PROTECTED-DECLARATION-REFERENCES.txt` | `f627569c4f27a501a46b3f50383ba7c0e8f0b182c70fb07ba56b58c9763d175f` | Exact occurrence scan; dormant deletion alias only and no calls to the frozen holes |
| `PROOF-GIT.log` | `1b3212e9c47d804658bdeed8a7a315804ccda29b53528caadb5eca4101c1d664` | Ordered exact commit/parent chain and binding footers |
| `PROOF-INDEX.json` | `dd749acd160675df39847a877695410b23fa09c2146349eb3ae1e977f4755f12` | 44 proof starts, 38 binds and 6 nonpasses |
| `PROOF-PINS-VERIFIED.log` | `fd85e153ddc134aaebe9991b637177ffe5eed2ad9d5edeca5721fd522e445c4c` | All 38 original pins reverified after D |
| `VALIDATION-PLAN.txt` | `e47e87dcdd5fc1c3e2692fbc2883ef020eae8b1ae30f45453d99ac0f5ea6e3c2` | Exact changed/new plus reverse-transitive dependent closure |
| `VALIDATION-STAGES-PLAN.json` | `28074d9fd346b25b9a1841a69410231c1672991663d8b266785021513678de50` | Topological light/heavy guard groups |
| `VALIDATION-STAGES.json` | `1c06806732e246134ffc11a5147811dab3b48f0ada70df2f238f7650b74f992c` | All native times, output and receipt hashes, sampled and conservative peaks |
| `INCREMENTAL-VERIFIED.log` | `fd5ed0d655f52db27ba3e5396b8edd414fa580c1ab59e770b4266f2c8155fe1e` | D38/38 and distinct package/207 |

| Validation artifact | SHA-256 | Native interval | Count / guard / individual peak / monitor peak sum / conservative peak-sum bound (B) |
|---|---|---|---|
| `package/dgamma/receipt.json` | `e5f1aba484ea9058d4620fd209bc04db440b69c14d9d3382ef1b858ace141c94` | 08:59:22.530088–08:59:40.733262 | 207 seeded modules, zero Building / 18 GiB / 1,029,275,648 / 1,029,275,648 / 1,029,275,648 |
| `d01-18/result.json` | `93fa87511dd3ea3fbd7ee1bd49a33781a16fdd8c79fb7ab704c715a8fb1cbf44` | 08:59:47.609535–08:59:50.830561 | 22/22 / 18 GiB / 309,182,464 / 775,340,032 / 1,111,818,240 |
| `d02-48/result.json` | `473f9f4520f2f76ec5d9c91dd78b6d58bea18b6107049b2bd373c9bf2c952a42` | 09:00:05.485559–09:00:06.510831 | 2/2 / 48 GiB / 279,363,584 / 279,363,584 / 279,363,584 |
| `d03-18/result.json` | `f8cae32c2e6fb2ca40cf5707a1e064c4cbeececbde7e0cb018c89d5255b73bdc` | 09:00:06.733816–09:00:07.258830 | 2/2 / 18 GiB / 267,911,168 / 267,911,168 / 527,941,632 |
| `d04-48/result.json` | `102860bd95a5dd902b6cdffd20a2b01941dbb1b42692ab928ee604103aa539f1` | 09:01:48.073179–09:07:37.471275 | 12/12 / 48 GiB / 13,053,673,472 / 13,053,673,472 / 13,053,673,472 |

The conservative overlap bound sums the terminal peaks of the natives whose native intervals overlap at a point; it is not the monitor-reported sampled sum. `d01-18` and `d03-18` use up to four import-independent jobs; 48 GiB jobs remain serial.

| Selected checked result | Guarded proof receipt | SHA-256 |
|---|---|---|
| Exact R16 CP3 antecedents | `a03-1/CP5L3R19CrossedCP3Premises/receipt.json` | `e38de517bc75864c2526360ed3f15c55611ec74606747a7203038f8f8d5420d2` |
| Full restricted fixed CP3 control at identity input | `a05-1/CP5L3R19FixedIdentityControl/receipt.json` | `0201483ee990eeaa8fc2cf7e2dbd577dc1a820539811a9b0a028290007b1a3bb` |
| Actual R12 input excluded by added bilateral premise | `a06-1/CP5L3R19FixedSwappedExcluded/receipt.json` | `6c997b6c3cedf5c7cbf0ba549d051115278be01bf05d98c1e835787e43b97e35` |
| Full restricted chosen CP3 control at swapped R12 history with A9 | `b04-1/CP5L3R19ChosenCrossedControl/receipt.json` | `3498284f31f6fbc6e2c235c96109b9a832d133bbb7bf157d715967b7ec5d32eb` |
| Endpoint guard at chosen map and returned tree | `b05-1/CP5L3R19ChosenEndpointGuard/receipt.json` | `dd57e87e2605e9217c4b6e28048473fb8af6adeff5b1f300e5d50e687aebc478` |
| Live-root guards under both directional scopes | `b06-1/CP5L3R19ChosenRootGuards/receipt.json` | `926e10b29f542325dd3d50ff1faf2d4619c8c765d58626a840e6fb1792f31233` |
| Old coupling transport on unchanged rows | `b07-1/CP5L3R19ChosenRowGuards/receipt.json` | `1ebff899b39c6f05ded82632cab4c12d83ad7abf393f545dfbf7c7e4060f52ba` |
| No adapter to the old input-map-indexed result | `b08-2/CP5L3R19ChosenNoFixedAdapter/receipt.json` | `7385ef5cc6f9e1575449830fec0dd01e90306e53ef65e4e7ebcadcdd04257067` |
| No old full coupling witness at the chosen map under A9 | `b09-2/CP5L3R19ChosenNoCoupledAdapter/receipt.json` | `d6fadd5044c449ee2b70a8f117fce0c48b27d25b363a14a015cee22417d4f80d` |
| Executable right permutation and both inverse laws | `c12-2/CP5L3R19RightPermutation/receipt.json` | `c75ef8b96d5f9a95c29106f62258b22945005ebde3d63d0668439229dfbda296` |
| Outside identity in both directions | `c13-1/CP5L3R19RightPermutationOutside/receipt.json` | `ea84ec5a9bafc35ff45b5b124cd39a496eaa99a7a88e7e706673ff3f50644b56` |
| Generic composition scopes given selected row witnesses | `c16-1/CP5L3R19ComposedPatchScope/receipt.json` | `db4622978afaa1bf82c67d4118e167eabf116b5dd15eaa474a288201dd283b66` |
| Actual sibling selector reads exactly the moved batch | `c18-1/CP5L3R19SelectedSiblingClaimsExact/receipt.json` | `e29b67e7d315ef1d752e469e7e1903e4e7f2a6da5ba8eb6e2130d3d9caaa8d1d` |
| Successful closure certificate from genuine finite checker | `c19-1/CP5L3R19SiblingPatchChecked/receipt.json` | `a7cbf9225479b51911646aa3b6321529939d3624f86b1ef7aadb119934ae6a8f` |
| Algorithmically composed map is pointwise identity | `c21-1/CP5L3R19SiblingPatchedIdentity/receipt.json` | `610a372918c2270899d15b249dcfef256cd01296c73fef1ce273e5078cf6e167` |
| Seven rejected batches | `c22-1/CP5L3R19PatchRejectionsChecked/receipt.json` | `61ff48fff90077a6166058a19f9f0b0ecd26535c2119607efd3a231070013cf9` |
| Both algorithmic scopes with actual stamped rows | `c23-2/CP5L3R19SiblingPatchedScope/receipt.json` | `f17efafa5eb1383906c244ac9e73262a6082d80e6c1e98b94019035c47000764` |

Nonpasses (no credit): `b08-1`, `b09-1`, `c11-1`, `c12-1`, `c17-1`, `c23-1`. No cache-refresh native was needed.

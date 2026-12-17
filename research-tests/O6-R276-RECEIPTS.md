# R276 — proof and incremental receipt index (2026-12-15 UTC)

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/r276/`; base `908c8ce31940778f8fe4c5fe37620f03328ec3a9`, source `9bfdef533eb42c9a2285fbcf56ce12782bbc63ec`, tree `7c00f71087ddea23fb09ed3d0d03126f0798c0a3`.

- **Proofs:** 27 monitor-owned serial natives, 16 guarded source bindings (A4/B4/C8, 853 lines) and 11 native rejects. First start `23:05:31.187766`, last end `23:20:44.495950`; max proof peak 4,435,378,176 B (A04-1, guard 48). `FINAL-PROOF-INVENTORY.json` pins every positive and negative receipt, candidate, associated streams, and guarded commit per pass. `FINAL-PROOF-VERIFY.log` rechecked all 16 proof source/TTC pins after validation.
- **Rejected starts:** A01-1/2/3 (missing direct `actionOwner`, successor equality orientation, then distinct prefix-through endpoint expressions) exhausted and reverted. B01-1 lacked `OccursIn` import; B02-1 attempted implicit bindings of explicit arguments and B02-2 lacked direct `beginTransition` import. C05-1/2 presented the suffix ordinal equality backwards (diagnostic showed the endpoint mismatch); C06-1 lacked direct append membership import; C07-1 used an indexed head argument that needed an inferred pattern; C08-1 lacked the direct owner projection import. No dependency rebuild or V refresh; no failure credited. C06 and A05 queued for machine-heavy admission before their actual native starts (23:17:11 and 23:20:35 UTC respectively); no foreign intervention.

| Validation output | Credited | Native interval UTC | Recorded max live peak sum (bytes) |
|---|---:|---|---:|
| `FINAL-PACKAGE` | 207 seeds, zero Building | `23:21:21.707590` – `23:21:38.673727` | 1,031,012,352 |
| `FINAL-D01-18` | 2/2 | `23:22:14.448986` – `23:22:15.904052` | 4,066,443,264 |
| `FINAL-D02-48` | 14/14 | `23:24:13.835880` – `23:25:08.957143` | 4,451,942,400 |

`FINAL-D-PREFLIGHT.log` proves exact incremental closure (no historical reverse dependents), light-group import independence and guard/topology split before launch. D01 used the four-job cap; D02 ran serially. D02 awaited other heavy monitors before its first native; only the interval above is credited. Per receipt all D source and TTC SHAs match guarded proof receipts. Package was separate, with quiet logs, 207 pinned seeds and no Building. `FINAL-VERIFY.log` ends with `INCREMENTAL OK 16 + package/207` for the exact base and source. No FULL, no repeated valid D, and no CP4SupportSolution re-elaboration. Source and post-validation gates confirmed production identity to `452420c73c59a6af2d204cafa6e722b3a0fff995`, R205 baseline SHA-256 `79f806ae3bf19782a6b57c80a296bd3b0f1d97371bb0878ecea9f9e724629420`, six protected modules, three spans, four verbatim holes and census `[1,2,0,0,0,1,0]`. Only the three historical untracked paths were observed.

```text
91309c94ffe66a32c897935e83fc7190bb28e45735912a51883ea88ea5222b71 ENTRY.md
b9b51b1f7fe1cd1b2147eb048ed81888f2b48967f14c6b0038ce855794882383 PRIOR-SOURCE-INDEX.txt
0686309afbe4694034442441ec323b2de9b7964f3ca36e04d9cde5d689826e2f FINAL-GIT-SOURCE.gate.log
78ee96bdace139b0ef59e457f2c2bcbe19212c11219d9a08053ff4eb80dc31f2 FINAL-GIT-POSTVALIDATION.gate.log
b32370b167a1ce21c0e58ec4a289eee6302dbacf7fb7c74933f84ef22c4dc428 FINAL-D-PLAN.txt
d5b85f66cf4961541c24c204e68b34e357b8f0994039cc38f33319cbb969c679 FINAL-D-PREFLIGHT.log
e383a3f30bb8c989c353da225480c14c3769122c8f426a1bd5bf8a93d00ed9de FINAL-PROOF-INVENTORY.json
716e9766e24dc49d4a959f49a21935c51374ad866192ba13064da00cb971b77a FINAL-VALIDATION-INVENTORY.json
f139cb21af8ad9e6c76e0c56265825561f49c257ada2e0f5f89cb3956e4d10a6 FINAL-PROOF-VERIFY.log
83ddaa695acf3e180e35b464064c0759c84148cfc91fae2df4f26a937995dec6 FINAL-VERIFY.log
a0e8905a7ec25fb20970ecf7bbb771dc5383521252ee3db3da0f348fb5e67b3a NEXT-LEAD.md
586a1f14ce8021be3322814cf4047a61dcf029cfc6e4c1328f4f168147f769f5 FINAL-PACKAGE/result.json
2c8064f7e42dca79f5ae15068a05cdefed4124a8b0a9c9995342c7f229585eee FINAL-D01-18/result.json
a74717d74b0c1b0a5820773156e0d2970b9e0f8c7a89a03d983ba1b72a6be286 FINAL-D02-48/result.json
```

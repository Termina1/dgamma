# R275 — proof and incremental receipt index (2026-12-15 UTC)

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/r275/`; base `21467d7c80f9ea559ae55dab3f1744b245e686da`, source `5a6aeb008315906d0e49834d2cdb800b0fc42eea`, tree `d2eee9c79ca01d8f34beb1062dbdeb686869c256`.

- **Proofs:** 26 serial monitor-owned checks, 21 guarded bindings (A3/B10/C8, 1055 lines), 5 nonpasses. First native started `22:40:28.652160`, last ended `22:55:48.555934`; max peak 4,482,187,264 B (B08-2, guard 48). `FINAL-PROOF-INVENTORY.json` pins every receipt, candidate, associated stream hashes and per-pass binding. Post-D `FINAL-PROOF-VERIFY.log` rechecked all 21 source/TTC pins. C06 waited in the supplied monitor's heavy admission queue before its own native start `22:54:15.318037` UTC; no foreign process intervention.
- **Nonpasses (none exhausted):** B03-1 plus-successor equality needed reverse orientation; B04-1 and B08-1 a missing closing parenthesis each; B06-1 wrong defining module import, native exit 0 with `Error` rejected; B10-1 explicit dependent gap endpoints required. B03-1/B04-1 also had verifier refusals (no stage, bind, or extra native). No dependency rebuild or cache-refresh V. No historical evidence changes; R274 P2 is additive.

| Validation output | Credited | Native interval UTC | Recorded max live peak sum (bytes) |
|---|---:|---|---:|
| `FINAL-PACKAGE` | 207 seeds, zero Building | `22:56:28.672410` – `22:56:47.758705` | 1,031,061,504 |
| `FINAL-D01-18` | 2/2 | `22:56:56.314119` – `22:56:56.654004` | 226,574,336 |
| `FINAL-D02-18` | 1/1 | `22:57:11.346663` – `22:57:11.719437` | 226,574,336 |
| `FINAL-D03-48` | 18/18 | `22:57:16.572992` – `22:57:51.641262` | 4,482,187,264 |

`FINAL-D-PREFLIGHT.log` proves the exact closure, light-group independence, guard provenance and split topology. The two light groups used the four-job cap; D03 ran serially. D source/TTC pins match the corresponding proof for every module. Validation restored the target source dates. No FULL, no repeat of valid D, and no CP4SupportSolution re-elaboration. Per-native attribution follows the monitor's constructed identity and the sole own `Building` line (no Building at all for the separate package). `FINAL-VERIFY.log` ends with `INCREMENTAL OK 21 + package/207` for the exact base and source head.

```text
12e718493f5b533c0b6ed84ac25450b1ed38ffe9636ca41b6dc48f8e4235aba7 PRIOR-ACCEPT.md
16edbd1a86fb3fe010eb5caf4a7a95d2aab07d7249ee5716aa70f2e4f50d4d18 R274-REVIEW-P2.md
6bd2cff7739e46d01980d90e642c93c7fd9218dddd4e49814aa28cbeb1054262 FINAL-GIT-SOURCE.gate.log
c892b58fa107958b83f6845428ff00270a1f02484a226bdec3fd4668766471b9 FINAL-GIT-POSTVALIDATION.gate.log
b608baa64fc532e1e62814da828bcbb611b6d2b428a1743dd59a87b2a9cba235 FINAL-D-PLAN.txt
b4e41dd51804d7a123069e33f7ddd3cbab6160469a8bf96b2e96fcd3887629be FINAL-D-PREFLIGHT.log
f2434b848c68fd91b65141d1cb59867df4da4b2a08d9b879e1c71efa9bae495a FINAL-PROOF-INVENTORY.json
aad6e01e8cf140e91eff40a86f9954c358e32bab4d1ac2597c34a712a3683040 FINAL-VALIDATION-INVENTORY.json
dab625afaf028dddfbeebad0b4ad6737c867fdd00d516a45ed8c31de12fb5bda FINAL-PROOF-VERIFY.log
b27ec6ebc85980637b9649835327c370df5c8d74cd2e3efb73fa8ee3d5ca36a5 FINAL-VERIFY.log
a536d3b94b2316f14cc955e94507e78fe76d414cda0d7d4966bc2acaf01df6ab FINAL-PACKAGE/result.json
fa9f164a15a4b3477a923f13c27c695eb5d4a8e2f990542321b4253e31ba3320 FINAL-D01-18/result.json
1d75593bc22ccf17d40fa2b4df0ef8ddda4dc8ceeeb79d77375ea351d6154243 FINAL-D02-18/result.json
07f1a989fcd24ea3a41417d7915cdb09399a7507270ced8d2d2ed551a5909677 FINAL-D03-48/result.json
```

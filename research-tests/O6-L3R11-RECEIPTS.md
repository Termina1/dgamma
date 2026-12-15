# L3R11 — receipt index

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/l3r11/`. All intervals are UTC. Each individual receipt pins source, TTC (or seed set), stdout/stderr, exit and peak. The incremental verifier lists every D receipt hash.

| Raw path | SHA-256 | Scope |
|---|---|---|
| `start.txt` | `75a026407d92e94645f0e544e83291b7f24c5d18aa39f618c2ff9715694c2a65` | Prior acceptance and published seal; 00:32:00Z |
| `L3R10-REVIEW-P2.md` | `76df5fbcb656bcf1464203eea51114e529e8c2c04104c3b94e3c14905ca25303` | Additive clarification of caller rebasing; no historic edit |
| `l3r11-proof-index.json` | `68a3c4732aa30c671c699dd5fb23000e05aacd5ab66bab2e997df86fd70b67fe` | 70 actual starts, 52 guarded binds, 18 nonpasses; source, streams and exact commit/parent bindings verified; all accepted proof TTC hashes still match after D |
| `l3r11-proof-git-readback.log` | `11b10fbbf3c2de6843d673436c15c8acf7cd28477072ec31223ef57e553b7696` | Bulk readback of proof commits, parents, blob IDs and paths |
| `A01-STOP.md` | `08601b774ee6a4dead2121ea3000eadc69ed9fdd5cf07a22648558a3258054e0` | Fixed-tape discard application exhausted and reverted |
| `A14-PARKED.md` | `55e69dd73dc56b5b04f7e3b1cebb55f2187451918c972bb1136a05170eae32ea` | Literal four-fiber constructor equality parked and reverted |
| `A18-PARKED.md` | `4e8b931c4615a5380efc7ce0a934b4a55b28cdd5e7b989ce4e76d0fde04dc902` | Monolithic vestigial runtime evaluator parked and reverted |
| `l3r11-source-gate.log` | `ed2602649729bb4d9b6b015d0697c87e9f9417fbaabf52f76b568a90efd67925` | Clean source, production, R205 and census; contemporaneous compiler candidate was foreign L2 |
| `l3r11-validation-plan.txt` | `386989ecd7057760b436ad48cf2d28b347032acede2975081c6e726533e51dfb` | Changed sources and all transitive dependents since `c25f278d` |
| `l3r11-validation-stages.json` | `193af9d7cf42f35889ee6f04cbed4295f266c73edde6c94d3281a53545ee521d` | Topological guard split; monitor enforces import independence of simultaneous targets |
| `l3r11-incremental-verified.log` | `ca8fc71fbc151a70640ae84ac9f0b6480f2d40ea29ee926c87fe8541c9cccb41` | Complete fresh D52/52 and separate quiet seed package |

| Validation path | SHA-256 | Native interval (UTC) | Count / guard / max peak / max live-peak sum |
|---|---|---|---|
| `l3r11-package/dgamma/receipt.json` | `b724946b92eeda081f7ef177545119605ba982a2a93f0300a422ebeb5e7813d4` | 2026-12-15T01:50:18.258355Z–01:50:35.819493Z | 207 quiet seeds, zero Building / 18 GiB / 1,029,275,648 B / 1,029,275,648 B |
| `l3r11-d-00-g18/result.json` | `3f5fb67025e7378d226d3af31dd244411eacc8b160ef2db88965edd22994f207` | 2026-12-15T01:50:47.476525Z–01:50:48.884769Z | 7/7 / 18 GiB / 299,745,280 B / 395,886,592 B |
| `l3r11-d-01-g48/result.json` | `01e52b4301ac09bf508cdd232a5962da72d7a67634ea4ec58242e31949dd6b42` | 2026-12-15T01:55:07.871109Z–01:57:04.826540Z | 45/45 / 48 GiB / 5,928,697,856 B / 5,928,697,856 B |

Proof natives: 2026-12-15T00:34:27.298090Z–01:49:37.303329Z. Max accepted peak 5,928,763,392 B. Nonpasses: 13 exit-1 diagnostics, one exit-0 diagnostic, four bounded native stops. No dependency rebuild or V refresh earned or was needed. No proof credits from rejected starts or compiler-free draft/evidence issues.

```text
INCREMENTAL OK 52 + package/207 c25f278d5c4de4a1ca31837e8030a2086e67e357 43dedfb9f58d71d520679f638d284acafe4325bd
```

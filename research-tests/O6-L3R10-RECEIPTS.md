# L3R10 — receipt index

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/l3r10/`. All intervals are UTC. Each individual receipt pins source, TTC (or seed set), stdout/stderr, exit and peak. The verifier lists every D receipt hash.

| Raw path | SHA-256 | Scope |
|---|---|---|
| `start.md` | `643d53725b55d7ce3b83243ec699673b6bc1ce6caa849cb0ab780e206fe96358` | Prior spot acceptance, seal and clean branch; 21:34:03Z |
| `l3r10-proof-index.json` | `1bf50836b123999a105101bb48f53cd07617094defbd4f444bad7bae7c624d66` | 90 actual starts, 54 guarded source binds, 36 charged nonpasses; candidate and stream SHAs and all bind footers verified, all 54 accepted proof TTC hashes still match after D |
| `A02-STOP.md` | `d5bc8216a3a1441ef4851e320478a2cdea3b0b8e005686e484eba50d9ca8a0f5` | Left site 11 concrete A9 packet, exhausted and reverted |
| `A06-STOP.md` | `f93b542ba53d2f2670b7291c70153da008e553218ea24df0bfc931344b8aec35` | Left site 12 concrete A9 packet, exhausted and reverted; Unit A halted |
| `B22-PARKED.md` | `a6f66f1a3a01cff01fff5c2eeae09f36fa94acec76c88d871d8e57596201d6f4` | Exact child global join, parked/reverted 2/3 |
| `B26-PARKED.md` | `79990d5e1e31f74274506e7f54dd5b1d0e2a994dc8be15a473bfb37c50f2dc78` | Concrete ordinal-list computation, parked/reverted 2/3 |
| `C03-STOP.md` | `8e69a477ac04282689ae79658e3d76f912cc943e1341e36246aa7487e9db09d5` | Shift-local standalone terminal generated-occurrence rejection, exhausted/reverted |
| `C26-PARKED.md` | `11a71ca34b48c3bf87b1d481881e0fa2b2bfa1c1210d5122e4f5088c47e9b230` | Identification-conditional O21 bridge, parked/reverted 2/3 |
| `l3r10-validation-plan.txt` | `e859ce60bb30f3c0e97cac200cec6fc959f4e931664b1b6fdccbb982bf5987bc` | Changed sources and all transitive dependents since `30105437` |
| `l3r10-validation-stages.json` | `9c11e2561dd721a224f6cf3806bd3146241eda677d4ccb4cbe5547231675de14` | Topological split by original guard class |
| `l3r10-source-gate.log` | `d04090f6e3b278528b134a3ef932dc4680013d1f2a009b5f772aeb5aa79b1851` | Source ownership, production, R205 and census; no compiler candidates at gate |
| `l3r10-incremental-verified.log` | `836f08c4210f9f32f753d1e60d80ce041b8034a9bcd6acecdbcb2f980875c14f` | Complete fresh D54/54 plus distinct quiet seed package |

| Validation path | SHA-256 | Native interval (UTC) | Count / guard / max peak / max live-peak sum |
|---|---|---|---|
| `l3r10-package/dgamma/receipt.json` | `b10b6d2aaa4239ce1aed003c3bb26df504a4236a80a9da9206a0a465283788ac` | 2026-12-15T00:18:35.713779Z–2026-12-15T00:18:53.677657Z | 207 quiet seeds, zero Building / 18 GiB / 1,029,275,648 B / 1,029,275,648 B |
| `l3r10-d-00-g18/result.json` | `ed144bf54a3b3ebd4a0738ae28273d3ebfef2a20593cda9dd8f9ea54871e41d3` | 2026-12-15T00:19:07.737757Z–2026-12-15T00:19:08.425757Z | 5/5 / 18 GiB / 241,680,384 B / 241,680,384 B |
| `l3r10-d-01-g48/result.json` | `6280926de4ab9c68fa7c4e0cc00f17c9cbfce50abb180134a2efb8c103d1595e` | 2026-12-15T00:20:37.758489Z–2026-12-15T00:20:39.672785Z | 4/4 / 48 GiB / 309,952,512 B / 309,952,512 B |
| `l3r10-d-02-g18/result.json` | `efcb8baa5c90a4702f057c1b741f4e26b234e120921729db1eb21c6749924238` | 2026-12-15T00:20:39.873311Z–2026-12-15T00:20:40.617729Z | 2/2 / 18 GiB / 275,464,192 B / 275,464,192 B |
| `l3r10-d-03-g48/result.json` | `d59e7aac45853643a0b5d3db47d4cdb8912ccee48f836b984c8290c36eebaa58` | 2026-12-15T00:20:40.831822Z–2026-12-15T00:20:41.334475Z | 1/1 / 48 GiB / 282,279,936 B / 282,279,936 B |
| `l3r10-d-04-g18/result.json` | `abca3003645e6ae0849da2930797107ae8e1cc8a19dd8dce2e63020d71bb5314` | 2026-12-15T00:20:41.516501Z–2026-12-15T00:20:41.965000Z | 1/1 / 18 GiB / 292,880,384 B / 292,880,384 B |
| `l3r10-d-05-g48/result.json` | `5467fae43fbd2d10ba37eacba6ce69ef03f90ac79fc4f54e6e3b4445f489a100` | 2026-12-15T00:20:42.186416Z–2026-12-15T00:20:42.620295Z | 1/1 / 48 GiB / 291,700,736 B / 291,700,736 B |
| `l3r10-d-06-g18/result.json` | `3ddd6d9109b6394a476b639d5e5d0f61134026c55bc453829d311d3d5a2ee795` | 2026-12-15T00:20:42.796170Z–2026-12-15T00:20:43.202829Z | 1/1 / 18 GiB / 255,442,944 B / 255,442,944 B |
| `l3r10-d-07-g48/result.json` | `9c2f9def5e184a0ad965d003a32c6710c4df6bc0d02964eafdde7cd25bce3d44` | 2026-12-15T00:20:43.421652Z–2026-12-15T00:22:31.445541Z | 24/24 / 48 GiB / 1,185,153,024 B / 1,185,153,024 B |
| `l3r10-d-08-g18/result.json` | `c787fab7846b8df6042a8f128150fcf1e0d3c41623ed9eb0dee33a3ce448023e` | 2026-12-15T00:22:31.641249Z–2026-12-15T00:22:32.332601Z | 1/1 / 18 GiB / 311,541,760 B / 311,541,760 B |
| `l3r10-d-09-g48/result.json` | `7d65a7df384c32f8b94291186c811dcc1d76089b474b243ded457537c00fb1f0` | 2026-12-15T00:25:11.741749Z–2026-12-15T00:26:42.144484Z | 14/14 / 48 GiB / 5,011,718,144 B / 5,011,718,144 B |

Proof-native interval: 2026-12-14T21:35:32.481722Z–2026-12-15T00:17:57.439398Z. Max accepted proof peak 5,015,142,400 B. The 36 retained nonpasses were 22 exit-1 diagnostics, two exit-0 diagnostics and 12 bounded native stops. No dependency rebuild or V refresh earned or was needed for final validation. Compiler-free command-preflight typos were not counted as native starts. The A02-1 tool wait detached before the monitor returned; the monitor produced its own later timeout receipt before the next lane proof start, and that actual native is charged.

```text
INCREMENTAL OK 54 + package/207 30105437369b5efd2379df2ccda0ac746fb82a2c c52fcfb33c2c69eaf86607633f69b35383fbea85
```

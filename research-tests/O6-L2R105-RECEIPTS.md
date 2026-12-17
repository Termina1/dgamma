# L2R105 — native receipt index

Work-relative paths. `proof-index.json` pins every proof candidate, receipt, raw stream, RSS and guarded bind; `source-blob-index.tsv` couples the final source Git blob and native pins. `validation-index.json` pins the validation receipts and streams, including all 207 package seed pairs. The monitor `livePeakSum` column is not an independent simultaneous measurement.

| Batch | Starts | Guard GiB | Building lines | Peak RSS (B) | Monitor `livePeakSum` (B) | First UTC native start | Last UTC terminal receipt |
|---|---:|---|---:|---:|---:|---|---|
| `proof` | 37 | 18/48 | 37 | 5233197056 | 5233197056 | `2026-12-16T06:20:05.813983+00:00` | `2026-12-16T06:51:41.367729+00:00` |
| `v-observed-trial` | 1 | 48 | 1 | 1488437248 | 1488437248 | `2026-12-16T06:27:53.710329+00:00` | `2026-12-16T06:27:55.009281+00:00` |
| `d-light1` | 3 | 18 | 3 | 1420558336 | 1420558336 | `2026-12-16T06:52:47.529888+00:00` | `2026-12-16T06:52:48.384439+00:00` |
| `d-light2` | 2 | 18 | 2 | 1465810944 | 1465810944 | `2026-12-16T06:52:48.664853+00:00` | `2026-12-16T06:52:49.621043+00:00` |
| `d-light3` | 4 | 18 | 4 | 1522909184 | 4428857344 | `2026-12-16T06:52:49.918935+00:00` | `2026-12-16T06:52:51.470439+00:00` |
| `d-light4` | 1 | 18 | 1 | 1448001536 | 1448001536 | `2026-12-16T06:52:51.760873+00:00` | `2026-12-16T06:52:53.102409+00:00` |
| `d-heavy` | 17 | 48 | 17 | 5236539392 | 5236539392 | `2026-12-16T06:52:53.438665+00:00` | `2026-12-16T06:55:47.223261+00:00` |
| `d-package` | 1 | 18 | 0 | 252329984 | 252329984 | `2026-12-16T06:56:06.065624+00:00` | `2026-12-16T06:56:21.964786+00:00` |

Proof caps: 60 s light and 150 s heavy; D caps: 90 s light and 150 s heavy; package cap: 120 s. Light D groups `3/2/4/1` were pairwise transitively import-independent before launch. The largest sum of final per-target peaks in a light group was 4,689,936,384 B (conservative, not a simultaneous sample). Heavy D and all proofs were serial; heavy queue waits were outside timestamped native intervals. Accepted non-package checks each have one own Building, no Error, exit 0 and a fresh TTC.

## Nonpasses (none is a mathematical refutation)

- `B05-1`: Missing direct defining import of `PacketSpineFailure` under `CandidateExecution`. `dgamma-raw/l2r105/B05-1/L2R105RejectedDiscovery/receipt.json` — `7d7adc0ad3daed9ff978821cea14994460afbc8bb0a0ca6cf6671e26a234d496`.
- `B05-2`: Missing direct defining import of `RootBirthAt.birthRoot`. Attempt 3 imported the R103 constructors/records explicitly. `dgamma-raw/l2r105/B05-2/L2R105RejectedDiscovery/receipt.json` — `f5633f37eeff010770fb9a5dae32f5aee8d69aaf4ddc3edfa5e7671dc93ba44c`.
- `B07-1`: Already-directly-imported `successAsResult` was opaque (`export`), so the observed success equation could not convert. `dgamma-raw/l2r105/B07-1/L2R105ObserveTrial/receipt.json` — `4922d0e0f4b4705c2a187e375f116d11b4c8a70b0e7e476fef911b20bdd67f7d`.
- `B07-2`: After authorized B03 visibility correction, exit 0 but both `ObservedTrial` and the target built. Uncredited, followed by authenticated cache-refresh V for the committed dependency. `dgamma-raw/l2r105/B07-2/L2R105ObserveTrial/receipt.json` — `bc3cf994eba260ec1b568c11ff2bf30d840887cb0bd9973e540a9354dbe11d22`.
- `B07-3`: Exact unchanged retry was quiet, exit 0, with no own Building (the target TTC from the nonpass was already fresh). No credit; standalone seam exhausted/reverted. `dgamma-raw/l2r105/B07-3/L2R105ObserveTrial/receipt.json` — `31c8be4ec3aa86a20e35dd8249dea838cb446c87a4b049d9854089b66c230ccb`.
- `B13-1`: Missing direct `DGamma.CP3` import of `transitionCount`. `dgamma-raw/l2r105/B13-1/L2R105AdvanceBound/receipt.json` — `31693d15c229f1963bb77f14cf176399921e2a2d1b3a6ac541d04e21eabdb936`.
- `B14-1`: Nested success Subset pattern left a conservative coverage gap. Attempt 2 consumes the observed `Right` value via projections and an erased constructor readback. `dgamma-raw/l2r105/B14-1/L2R105IterateLiteral/receipt.json` — `240b2e3be01180ec9493926fc0bbfa5747036ade060bcc146fd6e299f46a1085`.
- `C03-1`: Missing direct `advanceInput` defining import while eliminating the dependent itinerary. `dgamma-raw/l2r105/C03-1/L2R105IterationGeometry/receipt.json` — `885ed370f93606f8fabbede8d8c3eb29273910e17249fcab6f2da83ee2be609a`.

Supervisor authorized one B03 visibility-only supersession; the source body/signature did not change. Both binds remain in the index. Supervisor also authorized B14 as a separate count-indexed recursive seam, not a renamed B07 classifier. B06 kept its source, received its own V receipt after the authorized visibility dependency update, and counts once toward final D. The rejected B07 outputs have no credit and no source importers. No earlier registered exhausted seam was retried.

## Evidence pins

- `dgamma-raw/l2r105/prior.txt` — `bc249110d243add52f961799747e631d007730b57ad51f3ecba9f140120f0ce5`
- `dgamma-raw/l2r105/historic-source-inventory.tsv` — `6bb7b1239a08588ddbcb6eef7145d4a77013f409b9b175ccdd738f73a7b5cd72`
- `dgamma-raw/l2r105/source-closure.tsv` — `80a665e693d92c08941bb582b6f641f91ed29ac22cea8ef715be5c191bd807a7`
- `dgamma-raw/l2r105/proof-index.json` — `67f1d16f28182777c0437c83d94d7584966cf25d56a2ffc53fdb4f48d4031f5f`
- `dgamma-raw/l2r105/source-blob-index.tsv` — `0df8700db27bf743525682ba69038399c212af8dbc15757675fb4d7cfec92078`
- `dgamma-raw/l2r105/validation.plan.txt` — `f0548110b9a960e50c7ce4787aa2e7a86337ddaff3ae09a37ef9b129dedfdb82`
- `dgamma-raw/l2r105/validation-groups.json` — `b1fed2c8f0644ab3773fc4958429a8fabd5321ff5a70e3f37bc7a3474d12b1ee`
- `dgamma-raw/l2r105/validation-index.json` — `aa7e77959474943cbdf8be0927f32ce36aaa10ff1a4b1e7e86ef7cd52482c1e0`
- `dgamma-raw/l2r105/source-gate.log` — `0e77c16987de8a15601c8cdcd4cd77877abe3ddeb2dd12325e34def94a80f47d`
- `dgamma-raw/l2r105/post-validation-gate.log` — `4fbaaac2caf8f7fa26498c36cd784831444d29783b9e11882709fb7148f9e95a`
- `dgamma-raw/l2r105/incremental.verify.log` — `976c0e3345737e29da63f7bc36e2c55abfd984a66778633c7c2798e7b928fab7`
- `dgamma-raw/l2r105/proof-pins.after-D.log` — `a464658c3130b05b4728a5c3f17b761065b0faf41adc9d8fbc22a63d3e18ddbe`
- `dgamma-raw/l2r105/review.diff` — `d8f3e8aae2985ae3786e293749ceff3dd8cf5a47185d1a1edad62a0b9254e876`
- `dgamma-raw/l2r105/B03-visibility-approval.txt` — `afa6ae007bb20e0f4ec1753e7ce3b7b0579d5910d8542ba98be562958b18ac07`
- `dgamma-raw/l2r105/v-observed-trial.verify.log` — `c9b0466a5a09b59ea94a9af5c6b7c9be53d3697c2ba774adbdf53dfd4fd423af`
- `dgamma-raw/l2r105/O6-L2R105-AUDIT.md` — `891f9671ba10bc87e970e90351dd441e35a5a5bcb808c8f21aab3155c0cbb062`
- `dgamma-raw/l2r105/d-package/dgamma/receipt.json` — `1e1c79aac5929ec9259a23c00b24be8d403c4bb8caa0f7c96af6f49ed289d27b`
- `dgamma-raw/l2r105/v-observed-trial/L2R105ObservedTrial/receipt.json` — `9a1bdb90ed2449cc7bfe2ac6b0167efa166e5007e72e5e4fbe002add78660ce5`

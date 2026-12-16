# L2R92 — receipt index

Work-relative paths. `proof-index.json` indexes exact candidates, native receipts/log hashes (source, TTC, stdout/stderr), sampled RSS and guarded bind disposition. `source-blob-index.tsv` couples the 19 Git blobs to proof and D receipts; `validation-index.json` includes all 207 package seed pins.

| Batch | Natives | Jobs cap | Guard GiB | Own Building | Peak RSS (B) | Max live peak sum (B) | First start UTC | Last end UTC |
|---|---:|---:|---|---:|---:|---:|---|---|
| `proof` | 19 | 1 | 18 / 48 | 19 | 2,215,804,928 | 2,215,804,928 | `2026-12-15T23:58:43.070852+00:00` | `2026-12-16T00:04:04.172297+00:00` |
| `d-light-1` | 8 | 4 | 18 | 8 | 314,474,496 | 1,017,888,768 | `2026-12-16T00:04:56.381696+00:00` | `2026-12-16T00:04:57.596650+00:00` |
| `d-light-2` | 1 | 4 | 18 | 1 | 298,729,472 | 298,729,472 | `2026-12-16T00:04:57.919612+00:00` | `2026-12-16T00:04:58.397988+00:00` |
| `d-heavy-1` | 5 | 1 | 48 | 5 | 320,077,824 | 320,077,824 | `2026-12-16T00:04:58.740509+00:00` | `2026-12-16T00:05:01.483581+00:00` |
| `d-light-3` | 1 | 4 | 18 | 1 | 327,204,864 | 327,204,864 | `2026-12-16T00:05:01.783882+00:00` | `2026-12-16T00:05:02.450548+00:00` |
| `d-heavy-2` | 4 | 1 | 48 | 4 | 2,212,610,048 | 2,212,610,048 | `2026-12-16T00:05:02.825724+00:00` | `2026-12-16T00:05:07.248630+00:00` |
| `d-package` | 1 | 1 | 18 | 0 | 252,329,984 | 252,329,984 | `2026-12-16T00:05:07.571851+00:00` | `2026-12-16T00:05:23.695460+00:00` |

Native caps: 60 s light and 150 s declared-heavy for proof and D; separate seeded package 120 s. Proof serial. Light D groups were checked for transitive import-independence before launch; mixed groups ran serially in the topological group order shown. External heavy queue waits were monitor observations only; no external native was sampled, signalled or counted. Package stdout and stderr were empty. Every checked source had exactly its own single `Building` line and exit zero without `Error`.

## Exact evidence pins

- `dgamma-raw/l2r92/PRIOR.md` — `8fdae605baf560fd87a3276e3699fd5cda5715a6f70c5b87fc7d249d550863ee`
- `dgamma-raw/l2r92/PRIOR-REVIEW.md` — `c9c69ffb241d9b12ea942acdb066eec89f42d823b6478b44c3c099f67c1d20ac`
- `dgamma-raw/l2r92/O6-L2R92-AUDIT.md` — `778432bc82e81ed2d3dc1278ffebc657f4326ab727cf0c869d42141854017cf5`
- `dgamma-raw/l2r92/source-head.raw` — `7c965282a8be968b096e53bc27fb8d28f899555fad7d9dd5190facf3c46960fa`
- `dgamma-raw/l2r92/source-ls-files.raw` — `6178e8b220153567ca1d05381b3f6f5e09dab9353828655071f34e7c05b9668b`
- `dgamma-raw/l2r92/source-commits.raw` — `f134bc7d2979f7187a80af047a243b148c63d46716cd11bd872c436ef73d70dc`
- `dgamma-raw/l2r92/source-numstat.raw` — `956a1f952efd5d2076b10f10ad277550ea0bbcd3fd208aef250380c23b153953`
- `dgamma-raw/l2r92/source-status.raw` — `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`
- `dgamma-raw/l2r92/source-blob-index.tsv` — `0b5737f5647694540b8982d2ceecca551cfe57fe012bf6638f47b39aa89b3477`
- `dgamma-raw/l2r92/proof-index.json` — `1d87e58a349015123912c0c241f2be29c6f7d535795a9559531d4c54656845fb`
- `dgamma-raw/l2r92/proof-pins.after-D.log` — `50432749832e34d94ea05125fd45e5ca6f6cbea853e6d1f146053d2ebc9ad7aa`
- `dgamma-raw/l2r92/validation.plan.txt` — `7e03e39484da6efea1db52569e3b6b126c95572195f14686f245e98cd4a90a6c`
- `dgamma-raw/l2r92/validation-groups.json` — `f8a4065f081b0e5c2760dd57533da7a26b230048565b1e7d8f624119da8daeee`
- `dgamma-raw/l2r92/validation-index.json` — `ce217760955824ed68f65997f7aef9bd74c47af2a2058dbf42d67ec33e4f49bc`
- `dgamma-raw/l2r92/final-source-gate.log` — `c614a3c0d19692f484a3469273915d86a8de09c3d81c87f6fbe9aeffd2afe4cb`
- `dgamma-raw/l2r92/post-validation-gate.log` — `6c225a3e2215feae0048a2364797d92e09a882797b844232999d9ad82f0381c3`
- `dgamma-raw/l2r92/incremental.verify.log` — `3bdc9c4a440ad1ec6efaa66a3500e9ea8cee2c76938816eb2100e260af375183`
- `dgamma-raw/l2r92/d-light-1/result.json` — `1e01d7e88017fa58d5600e1431649a851074dd5af9dd2c498d25e1bc8dbf9879`
- `dgamma-raw/l2r92/d-light-1.monitor.log` — `282d7bebf7e90cbadcc353ccd29f8d5f5f24356175608eee6cf8ec20397be62a`
- `dgamma-raw/l2r92/d-light-2/result.json` — `29769efd074fffb7048b6900f5b3f16fed2114f7a570c21b6251f39cc63f273f`
- `dgamma-raw/l2r92/d-light-2.monitor.log` — `f64ef255454147b9f2fa37e1a2ccc19fddde0e24df456d16a7ac0605e7fd47b4`
- `dgamma-raw/l2r92/d-heavy-1/result.json` — `2514bc7ce993d368f959f150a730b5275d978b0d3aed74f6c0132c3b79b4f723`
- `dgamma-raw/l2r92/d-heavy-1.monitor.log` — `867eb4c27627fdd315eb63108914fa954b95b02beab3ef8448aa1dbbc80b1519`
- `dgamma-raw/l2r92/d-light-3/result.json` — `8ffd735e75d9ae9d0f01591fb790ba02317b6daacb96de9126835e6407056b84`
- `dgamma-raw/l2r92/d-light-3.monitor.log` — `5c24a6b5be5fd069674231b1b52177e76986a8f35c75d83762ef11c1eb082144`
- `dgamma-raw/l2r92/d-heavy-2/result.json` — `3f27921eb4f1cfdf6a68c74f2ebcb43698f880acab5de1a50ff01bdc6876c37b`
- `dgamma-raw/l2r92/d-heavy-2.monitor.log` — `3fee3bb3d8685698efb364ef515571e543311d42988879a98c31390c7ee8a7a2`
- `dgamma-raw/l2r92/d-package/result.json` — `dbf06de6836022ee433247dac7504b6bd3c518092a4e8ad48d880ee3c57a6e28`
- `dgamma-raw/l2r92/d-package.monitor.log` — `5c5fabbfea820aeecc335c6cdf11b091a1ba8944c8287bc7c6a708d6ea937c01`

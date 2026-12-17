# R266 — proof and incremental receipt index (2026-12-15 UTC)

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/r266/`. Base `158edde3921ad6de12067766183259de0be51d34`; source `86365c2a06835046c817cd9312f30c82233b9fd2`, tree `31710cec6d14943b26e33bb9835f21571343dd37`.

- **Proofs:** 54 serial monitor natives; 46 guarded bindings in 46 new modules, 1639 lines (A25/26, B4/26, C17/26). `FINAL-PROOF-INVENTORY.json` pins all candidates and the native receipts, streams and peaks, with guarded commit and source/TTC pins for each pass. First native started 15:24:23.419263; last ended 16:03:17.277304; peak 10,571,497,472 B. Logs retain heavy-slot waits separately from native timestamps.
- **Rejects:** eight uncredited: `A11-1` dependent observed-verdict index (fixed by the open-index consumer); `A13-1`, `A19-1`, `C05-1`, `C13-2`, `C17-1` missing direct imports (C13-2 exited 0 with real `Error`); `A19-2` accidental implicit-binder collision (renamed); `C13-1` reserved identifier (renamed). All those micro-units passed within budget. No prior exhausted or parked seam retried. No timeout, RSS stop, dependency rebuild, or cache refresh.
- **Seeded package:** 207 original seeds, zero `Building`, peak 1,031,061,504 B, 16:03:50.899951–16:04:08.709046.
- **Incremental D:** 46/46 exact changed + transitive dependent closure, no historical reverse dependents. D01 (14 light) 16:04:47.088406–16:05:02.025886, up to 4 pairwise import-independent validators with maximum sampled live peak sum 28,778,594,304 B. D02 (24 declared-heavy serial) 16:06:13.608961–16:07:38.005611, max 9,625,960,448 B. D03 (2 light) 16:07:38.232456–16:07:39.982002, max live peak sum 1,016,283,136 B. D04 (6 declared-heavy serial) 16:07:40.246320–16:08:02.206134, max 9,624,043,520 B. Every target exited 0 with one own `Building`, no Error, fresh TTC and monitor-restored target date; all source/TTC hashes match proof binds. No FULL, repeated D, forbidden rebuild, or migration. The final source-tree gate recorded only the historical three untracked paths, production/R205 pins, census `[1,2,0,0,0,1,0]`, and no compiler candidates.

```text
9166b4e1c4c684e0b4477064ae414f5e61890d08a9b66e8ac83349c909163e59 entry.txt
d08a9d299a81980f7a58996b5245407766234cf7ca562e9472380994076fb153 FINAL-GIT-SOURCE.gate.log
9aba84d45851cd9066db21df4f25ab17676c81e07785caceebe7e3438e55addd FINAL-PROOF-INVENTORY.json
cde4ce3db38360655dfef457bfd37f64fb1270a4a14def9e4250fa570325143b FINAL-VALIDATION-INVENTORY.json
4e9f4d55c1693deaf3489b0500ce6f7a06c9934fdc1d91ecf021d0de852ad28b FINAL-D-PLAN.txt
117c327ca15e45204a56157fb579a3271d8995bb825af96ec8a46b6bf77ad68a FINAL-D01-18-paths.txt
36950c3a6f997c9cfb384b81f4b603291a669e3fe436e9f6e6abbe656071a336 FINAL-D02-48-paths.txt
49923e23a22a29ce8a705c6bc86f42742061f00116afbbc71a81d5c884256b26 FINAL-D03-18-paths.txt
52cdc5ea013c05a755ec16e297166a7f59167df50b453c7f00dfde4964df76f1 FINAL-D04-48-paths.txt
5a907460edfd999bc3141573cf6596e8b603ce267f33d3d96c46169185fe99e9 FINAL-PACKAGE/result.json
4db5eea9b9454ccc6b950ee16e627023ff5eb66a7ba4467b74af2afb187fb418 FINAL-PACKAGE/dgamma/receipt.json
770243606e551356dacb9802570251c7dbb507660f16ff7c07c368f33a6b3eea FINAL-D01-18/result.json
4ad9114d36dd7e0cccde0a0a90f7626c15545953bbf294b6d86e239188757f69 FINAL-D02-48/result.json
9ccd43c242c3c46504d8585f3ee1aa9443b2e9bfb0ab02279786d938e0c8e8dd FINAL-D03-18/result.json
bc8b15437019ce8c9026df755aebebaec1a438c5715d20316775bb6aef8b5940 FINAL-D04-48/result.json
e4d703dc31fe513efab6d1bf46b598d8d908d3875985937fa30e3a24a58c487c FINAL-INCREMENTAL.verify.log
```

```text
INCREMENTAL OK 46 + package/207 158edde3921ad6de12067766183259de0be51d34 86365c2a06835046c817cd9312f30c82233b9fd2
```

# R254 — proof and incremental receipt index (2026-12-15 UTC)

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/r254/`. Base `867ef827926e24d918d900db535502b80a8333e3`; source `6802111efa4cde83f938e48a9ce6fa27990320c4`, tree `efd8e90b770c5c7abfdec55f938e7d82df463ef3`.

- **Proofs:** 77 monitor-spawned natives, 55 guarded bindings (A 21/30, B 20/25, C 14/22). Uncredited: 16 exit-1 diagnostics, six exit-0 own-target Errors. No native timeout, dependency rebuild, V, or RSS stop. A18 exhausted/reverted. `FINAL-PROOF-INVENTORY.json` records candidate/source and cache pins, receipt and bind hashes, exits, guards, RSS, times and paths. Maximum native proof RSS 4,510,859,264 B. First native started `07:28:08.459446Z`, last ended `08:15:10.746505Z`. C12-3's foreground wait timed out before the detached monitor got its heavy slot; that same monitor was collected after an ordinary exit-zero native and guarded commit. No relaunch or extra native.
- **Package:** seeded 207, quiet/zero `Building`, peak 1,031,012,352 B, completed `08:16:32.647593Z`.
- **Incremental D:** 55/55, all and only the invalidation closure, no older reverse dependents. Batches D01/D03 are 34/7 light targets (up to 4 pairwise import-independent); D02/D04 are 1/13 at 48 GiB and serial. Max native peak 4,536,614,912 B; max live peak sum 11,721,031,680 B. Last ended `08:19:39.694563Z`. Every D had one own `Building`, no Error, exit 0 and a fresh TTC; source and TTC SHAs match guarded proof pins. No FULL, repeated D, forbidden rebuild, or signal to another lane.

```text
d700a07cb63307a5e5fd1986fc6cfd924fe43ebc8507387d8e7f32edb775905a  first.md
370391a2a3aa3ba2ce86283a1a1d509f47f34444c0bad711a0fc16f4e5844dc8  FINAL-PROOF-INVENTORY.json
1e536a015edb09624e33d6e7cd27956f6e0fe946d7d398e4dfc136353d3c355c  FINAL-GIT-SOURCE.gate.log
ce55c06d5d9ea7b6a6afe3c916225403125900df43734b23d86740c1f29f2308  FINAL-D-PLAN.txt
6c94e9728c6ff995bb10358e46ed3d13f2b10c1891da882519ee6eaf8b48b564  FINAL-D-BATCHES.json
f846f588b527d03d78fadb44ea6b7ae05a39dd6718aa6f2657132a4dd3ee0797  FINAL-STATS.json
f5f270bfab4bafe03d4daa2f0dcf8e97e7de6a3f8d0af5ac0f0845d81c264d9d  FINAL-PACKAGE/result.json
89e67d1bd714915ceb8bb4d6fca5b8e5786d481bdc692444689443d0347afbf6  FINAL-PACKAGE/dgamma/receipt.json
bb429347db3a6bc0d7db9dd07fdf1ba0153c6a9762f0b13baba6346874a226c7  FINAL-D01-18/result.json
ab41874450dea36a885ef19182b8de381509cdd2be9a4a7670916326c6baedc5  FINAL-D02-48/result.json
8fe88baba5ac8c0abcb49451ea4cf4380b5156dc43363186324314a224e01575  FINAL-D03-18/result.json
106cb1ab41373efafe9652b95104344865581c88c33e4a6f43d04270daa888d9  FINAL-D04-48/result.json
1bb91ded87fceb1f9b134da36e156e0115f46b1ec0ceff2c39683eff4a6a777a  FINAL-INCREMENTAL.verify.log
```

```text
INCREMENTAL OK 55 + package/207 867ef827926e24d918d900db535502b80a8333e3 6802111efa4cde83f938e48a9ce6fa27990320c4
```

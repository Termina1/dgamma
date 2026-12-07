# O6 R212 main writer audit

R211 accepted CHECKED-PARTIAL at 9bf359b0/source a5c45ed2, external review 00cae1ef ACCEPT-WITH-NOTES/no P1; sealed and pushed 2c96768b7f7be541730452a6d273b898b22a8a5f; R212 starts there.

## R0 — R211 reviewer P2 repairs, documentation only

Entry verified `cp5-thm73-scoping`, HEAD and upstream `2c96768b7f7be541730452a6d273b898b22a8a5f`, empty index, only permitted untracked `paper/` and `review-o6-body-adversarial.md`, no owned compiler. Fixed entry clock 2026-12-07 20:22:20 UTC; absolute four-hour deadline 2026-12-08 00:22:20 UTC. The owner-machine 08:00/20:00 UTC monotonic identical-source cron FF is administrative only; no worker push/merge/crontab edit.

`O6-R211-AUDIT.md` SHA-256 `bae7d40c59d06357122cd17792594d20f9a832024f6718d1b68158b715cb4a22` → `16507565e83d1dfa821b24412417d5b1ce817a6c0d4974f15ee94bdf4ec03d76`. Byte spans (UTF-8; per-span SHA-256 below):

- Line 16 before (`8e42373d9f398597e50d523c3ae1b1336e31999a08423f6c6a483e560126fba5`): “original owner lookup and declared provision come from `AttachedRelease`, which already owns the actual earlier source ORemove.”
  After (`41aa70778323c098e6bc955a18654b3dd1ca7f532daaab1caf8d1a82bcaf42f7`): “the reached lookup is of the released child, not the episode owner. Its original owner lookup and declared provision come from `AttachedRelease`, which already owns the actual earlier source ORemove.”

- Line 16 before (`4fda0f0b5bfb000a2419eea428bcb034bce11718a41e15602605c4fc6201cde5`): “the Whole constructor carries its own exact run equation, and no reached grammar, lookup, or selector is a caller premise.”
  After (`f3600540edc240591ffe0121639b5316869f7d858d067b2377919dc3827009ab`): “the exact run-identifying equality is returned alongside the Whole certificate constructed on that run (not stored as a Whole field), and no reached grammar, lookup, or selector is a caller premise.”

- Line 51 before (`a5e5c48eea964bd515c794dc74e18ed0ce5acd19e963125d694c53f39888356b`): “`O6-R211-NEEDS-DISPOSITION.json` retains all 36 exact old statements and their checks;”
  After (`505d0fbf8a10ad589e3a512d0544afa6048e794261a18aa24f14128b6c63ff8f`): “`O6-R211-NEEDS-DISPOSITION.json` retains the 36 statement digests and their dispositions; verbatim original signatures are in `O6-R207-CROSSTRACE-NEEDS.json`;”

No predecessor archive was rewritten.

### R0 follow-up (parent steering; original R0 receipt retained)

`O6-R211-AUDIT.md` :16 before (`5efc72e753f35a0e9ea1cf85da38b907ffb5f54a085b3951af064175eed19fb6`): “Its original owner lookup and declared provision come from `AttachedRelease`, which already owns the actual earlier source ORemove.”
After (`4c2f47d74f7a304f3ea3a381f4971e5b26479e5bb5c2f90246ac412b5916aead`): “The original lookup is also of the released child, not the episode owner. Its lookup and declared provision come from `AttachedRelease`, which already owns the actual earlier source ORemove.”
Document bytes (`16507565e83d1dfa821b24412417d5b1ce817a6c0d4974f15ee94bdf4ec03d76` → `36cec6064b5341b585a180e299d67cb7ba1f4978493b374a348555e132d8b832`). Both native lookups target the released child.

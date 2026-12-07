# O6 R211 main writer audit

R210 accepted CHECKED-PARTIAL at 597095dc/source 181e839a, sealed and pushed b100ea47eeaf4875a15ca34d817fa1d246d9131e; R211 starts there.

## D0 — entry and reserved FULL window

- Entry 2026-12-07 18:40:43 UTC; `cp5-thm73-scoping` and remote-tracking ref both at the R210 seal, only the two permitted untracked inputs, index empty, no owned compiler. Lane overlap is recorded only by UTC timestamp. Fixed latest source cutoff **21:01 UTC**, native FULL cutoff **22:23 UTC**, outer limit **22:40:43 UTC** (no extension).
- Projected entry graph: **570 sources / 5,538 direct project edges**, zero missing DGamma module imports; **207** frozen production paths (seeded package only), **299** native positive candidates, **51** exact negative-contract candidates including import-blocked ones, and **11 legacy / 1 standing R137 / 1 retired**. Two historical R182 `Negative`-named paths have no contract and are dependency-blocked; filename is not authority. Dispositions at entry are historical, not reused as fresh D passes.
- R205 validation-plan authority `1b5b2658…`, negative-preflight authority `6a36ca4d…`, SHA + symbol + exact diagnostic; later contracts only if separately authorized. Full plan will regenerate from the final source boundary. Archived projected plan/cost map retain every path and transitive prerequisites.
- R208b 233 native research attempts plus package took 56m59s complete traversal (54m04s observed native); all latest known final checks together project 55m42s native before new proof work. Largest known targets: R23 958s, LocalDiamond 497s/50,506,944KiB, ordinal capital 455s/44,811,504KiB, reached blocks 243s. Reserved 82m FULL (about 25m over the historic elapsed), then ~18m evidence/gate. Seed pins reauthenticated at planning (including CP4SupportSolution); no production target rebuild. LocalDiamond only 52GiB guard, others 48GiB. Disk at entry ~15GiB; 7GiB admission floor, 5GiB running floor; no cleanup or TTC archives.

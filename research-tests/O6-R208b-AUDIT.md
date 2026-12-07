# O6 R208b continuation audit — main writer

R207 FINAL GATE at 2195899b ACCEPTED CHECKED-PARTIAL; docs-only D4 seal c1f99b7a; external review ACCEPT-WITH-NOTES, no outstanding issue. R208 had no final gate: resumed at P06 8cc93b5a after quota stop.

## Entry / timing

- Branch `cp5-thm73-scoping`, entry `8cc93b5a19565d6c4e13841ce8fa52cfd0c4a05e` at 2026-12-07 14:32 UTC. Not a new R208 budget. Own deadline 18:32 UTC; proof cutoff no later than 16:00 UTC, validation cutoff no later than 18:12 UTC, reserving final evidence and gate.
- The sole tracked dirty file was `research/DGamma/CP5O20BlockResolverFrameSpike.idr` (+18, -0), incoming P07 `o20RetiredProviderHead`. Index empty; permitted untracked paper and review only. Detached evidence starts from that exact snapshot, not an earlier compiler result. No `/tmp/dgamma-r208` survived. Earlier R208 commit history is available; old raw ledgers, streams, machine receipts and exact attempt counts are missing, not reconstructed from git.
- P07 precedes any other proof micro-unit. At most one newly authorized disposition check on incoming bytes; failure or unauthenticatable check requires exact rollback and receipt. No new proof declarations in that case until disposition closes. S10/10 and T8/8 complete before the restart; P01–P06 committed. P capped at 26 total, W at 10; two exhausted 3/3 units stop the seam. No exhausted statement retry or self-extension.
- No production edits/check target, cold package, wholesale reseed or support-solution re-elaboration. Package and production imports use authenticated seeds. Main RSS guard 48 GiB, unchanged LocalDiamond only 52 GiB. Own detached monitored compiler, no cross-lane FS operations or signalling; overlap timestamps only.
- Validation must be full import-closed, not a clean-tree claim. Intentional negative contracts, actual broken roots, their blocked descendants, retirement and cutoffs are distinct from positive own-target PASS. Prior receipts do not certify new execution.

## P07 disposition (first and only new check of inherited unit)

- Incoming SHA-256 `cb9adce23def8e4ccd99ed5ea38936bee0299b64f85aa25716c8f99e8d0ebeaa`. Exact source, binary diff and untracked inventory preserved.
- `P07-disposition`: own Building, exit 1, 2026-12-07 14:34:28.232748–14:34:30.843615 UTC, 2.611 s, 425968 KiB sampled. The generic retired head Refl stops under the opaque delayed provider conditional (`flag` vs `True`), despite direct imports of the defining operations. This is elaboration failure, not a counterexample to provider invariance. Transcript SHA `7d9c7909708ad6cc843ad37c44e4888a9212b63c07847d343131358d20c76726`.
- Restored byte-exact HEAD resolver module SHA-256 `0d34ff909276ed7344c672a8d62e687300842b2489ce6594f4eb4fd89b13ade0`; no P07 commit or further attempt. The unused predecessor TTC becomes stale by source mtime; fresh target validation is required before any consumer.

## Checked source work (source boundary `3274d969f31fbf9c56e98652f50eca7bf916c802`)

- **Historical R208, no recreated native evidence:** S01–S10 and T01–T08 are the committed source units. S separates root-free/core and external order under `O19AtMostOneExternalBlock`, including the nine root/root cases. T transports exact source-to-replay child/root control metadata and reasons when their witnessed lookup/release boundaries agree. P01–P06 assemble coverage, reached decomposition, endpoint, full replay premises, external order and operational result on the SAME expanded run **conditional on the existing WholeBlock/Reached packages**. Neither the pre-stop commit history nor a rerun of current bytes is an authentic early attempt receipt.
- **Retirement/removal, general:** P08–P12 consume the actual ordered-entry name decision and one actual observed provider candidate (both flag variants), induct over entries, lift through `resolveView`, then decode the native `RetireSuccessView`/`RemoveSuccessView`. Retire leaves even an ACTIVE provider eligible; Remove's guard forces Inactive. P08-1 and P13-1 failed conversion; P08-2 and P13-2 passed with observed constructor elimination and exact action-indexed transport, respectively. Neither seam hit 3/3.
- **Two exact expanded resolver proofs:** P13–P14 cover all seven classes on the SAME installed spine; lifecycle uses installed owner and immutable-component transport, while child/root Insert/Retire/Remove are resolver-inert. P15 `o20InstalledActorBodyResolverExpanded` and P16 `o20WholeInstalledBlockResolverExpanded` prove the literal first two R207 field types (no additional premise). “Unconditional” here means no new restriction beyond the original `InstalledTrace`, production shape and endpoint disjointness hypotheses. It is not a producer of either the body or a swapped run.
- **Three conditional early-Begin proofs:** P17–P20 name `O20AttachedRightOwnerExclusion` and derive the owner lookup frame from it and the original `NoGeneratedChild`, rather than presupposing a lookup/Begin/result. P21–P23 prove `o20DisjointBlockObservedEarlierBeginExpandedConditional`, `o20DisjointBlockActualEarlierBeginExpandedConditional` and `o20IncomparableInstalledEarlierBeginExpandedConditional`. Each differs from its archived field by the same named extra premise: no right root-Insert, Retire or Remove in that exact left body. The existing conditional legacy bodies and all five original fields in `O20ExpandedBlockResolverObligation` stay intact; the three original early-Begin field values remain OPEN. The five-field record is still not inhabited.
- **Fixture vs theorem:** P24 `r208ForcedRootNotExcludedByChildCheck` checks a native attached core/bundle fragment where `NoGeneratedChild 2` holds and root-Insert2 violates the named exclusion. It does NOT supply every premise of a complete early-Begin, sanctioned-block or Thm73 counterexample. P25 proves strict legacy bodies imply the named structural exclusion. No inference from mere expanded `ActorLifecycleOnly` is made.
- **W01–W04:** W01 repairs `R193InstalledBlockResolverPositive:r193FrameActorOnly` as the concrete legacy spine (one actual yielded child followed by Finish). W02 exercises the exact expanded whole-block resolver under nonempty `ServiceA`; W03 actually applies the expanded conditional earlier-Begin result using the strict-to-expanded embedding and P25's derived exclusion; W04 applies native retirement to the live provider and still resolves to provider0. Every W change had its own positive check; the full-D outcome on final bytes is recorded separately. No attempted rewrite of `OwnCutSafety` through a failed CrossTrace dependency; no consumer rewired to a type spec or given a fabricated value.
- **Budgets:** P slots 25/26 inclusive of six earlier completed slots and P07 exact rollback. P08–P25 = 18 checked source commits (20 invocations). W slots 4/10, four checked source commits. Continuation P/W source phase = 25 native invocations, 22 accepted source commits, 3 rejections including P07. No self-extension and no exhausted seam retries. Full validation compiler invocations are separate from source attempts.

## External-order gate: L2R17b X fallback, not an O19 refutation

Supervisor-verified steering: lane X14 `d688ca0f` checked production projection
`sameExternalRootBirthWord`, exact native word outputs `[4,5]` / `[5,4]`, and
`twinsExternalOrderRejected` for those two ten-edge runs. This is native
`SameExternalOrchestration` negation on those runs, no `SanctionedBlocks`
inhabitant. X9′ authority unusable; the global decomposition, replay, safety
and uniqueness premises are not packaged. No frozen conditional primitive,
full O19/O20 interface or Thm73 is declared false by X. No lane files, TTCs or
imports were accessed. `O19AtMostOneExternalBlock` remains the named
restriction for any conditional whole-block construction; the uninhabited
unconditional specifications and the 36-statement debt remain explicit.

## FULL validation method

- Source froze after W04. `VFULL-PACKAGE` is the seeded production check;
  no `src/` file is a fresh check target. Verified each of the 207 production
  source/TTC pins at entry and around native invocations; SupportSolution TTC
  `0572d487cd7d341c091a94b5fa1d6d6685eade50c2b618f38ffc19fca7dce340`, mtime-ns
  `1788997534601237763`, can never be refreshed by this driver.
- `full-validation-plan.json` enumerates all 555 tracked Idris paths and
  direct/transitive project dependency edges; explicit library imports,
  retired alias resolution, immutable hashes and negative-contract provenance.
  The full scope is not just the 32-path changed/dependent closure. Expected
  negative is an exact diagnostic/symbol/source-hash contract, not filename:
  the two R182 `Negative` fixtures are constructive positive checks if ever
  importable. Standing R11 exclusions and R137 record-only authority remain.
- Native validations use detached, exact-source targets with one own Building
  line, exit-specific diagnostic, sample RSS and authenticated positive TTC
  output. Each accepted target has import-closed prior fresh research success
  or seeded, package-checked production. The package has zero Building lines.
  Full-D cannot reuse W or old R208 source checks as validation PASS. Any root
  failure blocks descendants; missing prerequisites do not use stale TTCs.
- Live diagnostic stream and observed compiler-exit time, exit, command,
  executable path/hash, source/runner/common hashes, TTC metadata and RSS
  samples survive in the archive. Early P/W records used a one-second
  monitor with finish recorded at receipt closure; from W04 the actual exit
  **observation** timestamp is also recorded separately. Logs are not inferred
  from Git. No own compiler overlap; other-lane overlap is timestamps only.

## Native validation and evidence result — before owner gate

**Full traversal complete.** All 555 extant tracked source paths have a final
import-closed disposition: 207 seeded production (package verified; not individually re-elaborated); 193 fresh own positive PASS; 1 fresh own BROKEN; 102 blocked by untrusted/missing import; 39 fresh expected-negative contract PASS; 11 legacy not applicable; standing gate; 1 pre-existing R137 BROKEN (record only; standing gate); 1 retired source; execute neither moved file nor old TTC.

- `VFULL-PACKAGE`: seeded PASS, exit 0, no Building, 16.186s,
  230,384 KiB sampled. Not 207 fresh source elaborations.
- Unchanged heavy LocalDiamond: VFULL-217: fresh own positive PASS, 497.285s / 50,506,944 KiB sampled. UniqueRawNameOrdinalCapital:
  VFULL-220: fresh own positive PASS, 455.407s / 44,811,504 KiB sampled. These are native work, not stamped from R205 logs.
- Changed/new active source set: 7 paths;
  exact changed-dependent closure: 32. Full plan
  and final disposition record every other path as well.
- CrossTrace: `VFULL-277: fresh own BROKEN`. The own error at line 47 is the expected
  *standing proof gap* (legacy-function versus unconditional result), not a
  negative fixture contract. Its requirement and bytes are unchanged.
  R193 final fixture: `VFULL-286: fresh own positive PASS`. Previous R207 affected104: 102 blocked by untrusted/missing import, 1 fresh own positive PASS, 1 fresh own BROKEN.
  Earlier R206 affected117: 102 blocked by untrusted/missing import, 14 fresh own positive PASS, 1 fresh own BROKEN.
- Source epochs, authentic negative rejection contracts and positive target
  TTC stamps are available in named records; retirement and the inherited
  R137 record-only failure were deliberately not compiled. Cutoff/safety
  traversal stop reason: `None`.
- New native ledger: 259 records =
  255 accepted outcomes /
  4 rejected outcomes (not distinct modules).
  D alone: 234 invocations, including the
  seeded package. Maximum sampled own RSS 50,506,944 KiB
  (`VFULL-217`); cross-lane overlap sampled in
  16 invocation streams (timestamps only).

Fresh own BROKEN roots (not negative contracts):

- `research/DGamma/CP5ConfluenceCrossTraceSpike.idr`: own `VFULL-277`, record SHA `e358cec23cb05f5f0867e8813e06702e4aff3c08a17ba1f9edb5c4622963a5c9`.

### Protected bytes and archive

- Production `src/` and `dgamma.ipkg` byte-identical to `452420c7`.
  CP3 blob `eeaa70aa4414648bb2a1173d58244267997d16d7`; checks SHA-256
  `4f6fee4bd1d937a7836d7ce61ed7c91e782f6ed82b3766a7164b7f4316659fab`.
- LocalDiamond `9f921617`, DeletionChain `91e8fd29`, CanonicalSort `eb0ab7b9`,
  CrossTrace `666d1862`, RenamingComposition `833bd345`, O19Surface `da358a49`.
  Adjacent suffix `1470 B / 2d01486b`, O19 body `1286 B / cbd09543`, bridge
  `3243 B / ac5304c1`. Four full hole declarations, bodies and census
  **4 = 1/2/0/0/1** unchanged; seven-path vector **1,2,0,0,0,1,0**.
- `O6-R208b-RAW-EVIDENCE.tar.gz`: 2139 members, 11,051,150 bytes,
  SHA-256 `634c50a5c6755ae10a43ae35e75ac5df28b7358c5d0f292c182af0f05c476ba4`. Anchor `3274d969f31fbf9c56e98652f50eca7bf916c802` (source only). Raw logs,
  status/index/seed pins, per-target sources + outputs, old-evidence gap,
  incoming rollback and all22 continuation source commit receipts retained.
  The D artifact commit and any eventual docs-only seal are intentionally
  outside their own archive. Mechanical verification PASS is not external review.
- Exact closure: `O6-R208b-FULL-PLAN.json` and `O6-R208b-FULL-DISPOSITION.json`.
  Costs: `O6-R208b-PER-MODULE-COSTS.tsv`. Boundary counts: `O6-R208b-SUMMARY.json`.
  Sources: `O6-R208b-SOURCE-RECEIPTS.json`. No own compiler, no staged files.
- The archived prose renderer emitted all three documents before tripping on
  a trailing `PY` marker. Removing that marker in a temporary replay reproduced
  all three generated documents byte-for-byte; no native output or archive
  member was changed. The package/check driver and mechanical verifier passed.

## Next proof debts (no proof attempts in invalid contexts)

**Unconditional O19 / 36 statements.** The source observer covers seven
forms and all 49 products, and the transported metadata retains exact
child/root lookup, parent, release and previous-root evidence. This supplies
neither a genuine early application nor generic whole-block external order.
First construct sound expanded pair/row/column replay (for conditional work,
keep `O19AtMostOneExternalBlock` and exact actual guard evidence), then native
local-site/grid/count/origin laws and a full finite chain on one run. Derive
reached grammar, installedness, outside-lifecycle frames and literal word/order
from that run. Consume them with P01–P06 to discharge the whole/reached/operational
packages. The unchanged unconditional CrossTrace call requires the universal
inhabitant, not a type-only spec, an independently chosen cursor, the two new
O20 resolver equalities, or a conditional adapter. A possible future frozen
scope revision requires a separately recorded owner gate; none was attempted.

**V (A15).** Await an import-valid `ChronologicalOccurrenceHistory` context;
then use only the authorized different-premise two-path literal append
restatement. Neither the old coherence theorem nor the weaker exhausted
left-only statement was retried.

**B — canonical discharge → D5.** Freshly validate `CurrentNameRebase`,
`ChainCurrentDisappearance` and the actual R204 capital first. Produce all
three agreements (current-present names, actual parent references, actual
provider references) at the canonical boundary, then derive D5 from the live
whole deletion-chain result. The conditional ALL-name adapter is not a
completed canonical proof; no supported-only map or caller-supplied cut is
a substitute.

**A — ordered zip → synchronization.** Existing E8 provides literal native
histories plus a permutation pairing, not an ordered canonical zip. Need
support-order induction, predecessor-A6 ALL-name cut, real supported and
unsupported runtime skips, actual R198 whole histories, and conditional-first
synchronization in revalidated contexts. Ordinary/deleted scanner edges
cannot be dropped as epsilon.

**C remains ineligible.** No proof body or hole was attempted, edited or
renamed. Owner retains scope, final seal, reviewer scheduling and push/merge.


**Candidate CHECKED-PARTIAL only: final supervisor gate and docs-only seal are pending.**

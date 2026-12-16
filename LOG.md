# LOG.md — the only memory between shifts (append-only; one line per fact)

Goal: fill the 4 holes in research/DGamma/CP5Confluence*Spike.idr (Theorem 73 confluence). Paper: ~/.pi/agent/pi-lab/tmp/webfetch/cordis-paper.txt (Thm 73 l.2301–2330; Lemma 71–72 before; Def.60 l.1865; Lemma 56 renaming). History (read-only, huge): /Users/vyacheslavshebanov/Work/dgamma-findings-draft.md.
Holes: CrossTrace selectOperationalCanonicalPermutationSpike (l.300) + canonicalSchedulesConvergeSpike (l.562); CanonicalSort sortClosingFreeTraceSpike (l.3943); RenamingComposition replayedCanonicalToOriginalEndpointSpike (l.2737).
research-tests/ holds ~1000 fixture modules from earlier shifts; use as examples, never "validate" them.

FALSE unconditional adjacent-block operational swap (CP5O19*: operationalAdjacentBlockSwapSpike / o19ActualOperationalBlockSwap): when both adjacent blocks attach forced roots, swapping forces distinct roots 6 and 2 equal (18-edge source, research-tests R214). Fix = swap UP TO RENAMING of names registered inside the swapped blocks (Thm 73(2): "after a renaming as in Lemma 56"); built on that pair in R220/R221 (CP5O19… modules, grep Renamed). CrossTrace's call at l.47 still uses the unconditional one — that is why CrossTrace does not build.
FALSE production DGamma.CP3.confluenceTheorem as stated (lane3 CP5L3R16ConfluenceCandidateRefuted, 19-edge host): the A9-fixed order-preserving map pairs programs of lengths 2 and 1; the identity map satisfies the endpoint. Map choice alone cannot fix it (L3R29: a childful child has no compatible right peer under ANY renaming); a births-only matching premise is also insufficient (L3R33/35: a one-sided generated Retire forces opposite final bits). A repair needs "same inputs" to match births AND generated Retire/Remove of still-resident children (bilateral kind + current generation), or a formulation closer to Def.60 + same orchestration steps. Changing CP3 re-elaborates DGamma.CP4.SupportSolution (160 GiB, 16 min): take the heavy mutex, run alone.
FALSE O21 helper L3R7OriginalEndpointObligation at the accepted maps (lane3 L3R15).
FALSE greedy selected-root-move normalizer spec (GeneralAdmittedMoveExistenceUnique) and terminal root-slides-only iteration on the from-empty source (lane2 L2R24/26/27/29): every zero-measure path passes a word where root5 has no admissible phase. The normalizer must reorder internal controls (look-ahead/group moves); measure = lexicographic per-root distance in orchestration order; global total distance is NOT monotone (L2R16).
FALSE actorLifecycleCoreIntoAttached reverse inclusion (R206).
FALSE unconditional operational O19 for two root-bearing selected blocks even as a type: o19WholeNoTwoSelectedRootBirths (R212) is a necessary condition.

PROVED swap up to renaming 6<->2 on the exact R214 pair: full BA execution, all six births, [0,4] decomposition, 15-field replay bundle, literal external inputs (R220/R221, main).
PROVED LocalDiamond and DeletionChain (0 holes); A9 placement certificate on a scheduler output (lane2 L2R30); closed production CanonicalSchedule for a non-trivial sibling-removal normalization (lane2 L2R50); exact unconditional o20DeletionRetainedClosingBirth and o20EveryDeletedGenerationSelected (R203); everyPresentVestigialSelected (R204).

DEAD-END interface == vs primitive equalNat never reduces in proofs: route through explicit DecEq/Eq dictionaries and import the defining module directly.
DEAD-END projecting export (non-public) whole-path records across modules: the projection is opaque; make the definition public export or prove from the producer.
DEAD-END with-blocks and let-aliases inside proofs break reduction; use where-local helpers.
DEAD-END elaborating big fixture certificates against computed runNative (elaborator grows monotonically, >48 GiB): prove from producers instead of normalising the fixture.
DEAD-END A15 two-path append equality via CP5O20OccurrenceStampedHistorySpike projections (opacity around l.218/241).
DEAD-END pushing the 64-elementary-crossing decomposition through renaming (intermediate crossed pairs would need Remove<->Insert or a free ServiceA key): swap whole blocks instead.
PROVED selectSupportedCanonicalPermutation: the two accepted enumerations are joined by fixed-goal transpositions of incomparable actors in the common supported reference (Thm 73 proof, lines 2363–2365); native realization is not part of this proof.
PROVED o20RebaseWellFormedCut: a well-formed source runtime relation rebases across bijections agreeing only on present names; present parent/provider references and absent tables/controls require no additional assumptions (Def. 58; Lemma 56 lines 1763–1775).
PROVED o20ModuloLiveStampsMatch: actual paired Insert/Remove preserve the complete live generation-stamp match, including physical ordinals, through occurrence synchronization (Thm 73 proof, lines 2356–2363).
PROVED canonicalConvergenceFromSynchronization: a native modulo-stamped synchronization yields the full CrossTrace convergence result at the accepted current bijection via bilateral scanned generations, well-formed references, and supported birth correspondence; general synchronization extraction remains open.
FALSE literal-name swap for every safety witness: the stale CrossTrace wrapper is now restricted to LegacyActorOnly; the same inherited stale call still blocks direct importers through CP5O20OperationalProgressSpike.
PROVED extendFiniteNames: any finite injective source/target birth pairing extends to a Lemma 56 bijection fixing every name outside the two rosters; identity pairs protect literal external names (paper lines 1763–1775).
PROVED trySelectOperationalCanonicalPermutation: the selected incomparable list path is checked on native reached blocks one by one, and any success gives the exact O19 package using real literal-name diamonds; unsupported paths may be rejected.
PROVED selectOperationalCanonicalPermutationSpike: derives bilateral support matching and selects licensed incomparable transpositions in the accepted common namespace, with no literal-name native replay claim.
PROVED canonicalSchedulesConvergeSpike: composes the licensed local diamonds and the co-renamed lockstep episode laws to derive both canonical endpoint observations; the native episode denotations and local laws are explicit inputs, not extracted here.

PROVED sortClosingFreeTraceSpike: ranked local progress yields a total checked sort, transporting replay, endpoint, input placement, and registration accounting; strategy production is not proved.
PROVED replayedCanonicalToOriginalEndpointSpike: compose original effects and controls through canonical replay, using exact discarded-generation certificates for vestigial omissions and explicit birth metadata alignment for childful pairs.
PROVED o20SelectOperationalProgress: every selected literal-name step passes the actual actor-only roster check and reuses the same O19 replay for reached uniqueness and inversion decrease.
PROVED o20StoppedOrderEqualsGoalZeroGap: a stopped reference search is at its goal if the stopped roster passes the actor-only check and its target inversions have zero physical gap.
PROVED o20NoGeneratedFromActorBirth and o20ActorRoleWordInvariant: both inspect full native bodies, retaining attached orchestration without mistaking root births for child registrations or controls for activation roles.

FALSE ClosingAlignmentProducer: R15 supplies SameOrchestrationModuloGenerated, authentic A9, uniqueness and both canonical schedules, but O21 alignment would produce the refuted accepted-map endpoint (CP5L3R69ClosingAlignmentRefuted).

FALSE Thm73(2) exact original endpoints (Def.53): identical root insert/retire plus optional closed registration yields a retired reserved-key plugin only on one side, with no explaining Lemma56 map (CP5L3R69PaperEndpointRefuted); canonical/pruned endpoints are not refuted.

FALSE Thm73(1) root-first canonical form: an open registrar lawfully registers C reserving k, C is retired/removed, then root P reserves k; moving P to the front blocks C under every fresh-name choice, even if its controls are dropped (CP5L3R69PaperEndpointRefuted; O-Insert line 1281, Thm73 lines 2303–2305).
PROVED paperThm73Part1Refuted: the atomically checked open-registration trace meets Defs. 60/69, quietness, failure-freedom, well-formedness and raw uniqueness; original orchestration order and both placements form a cycle for every candidate and every permitted name bijection (Thm. 73(1), lines 2303–2305).
FALSE literal Lemma 71(2): adjacent L-Finish of 0 registers 1, then O-Insert of distinct 2 names 1 as parent; the parent premise fails if the insert goes first (O-Insert line 1281; Lemma 71(2), lines 2241–2260; this is not a root insertion).
PROVED openNotAdjacent71 and lateRootCrossingRemovalBlocked: the actual Thm. 73 trace has no eligible Lemma 71(2) pair; hoisting the late root would first have to cross a removal that frees its provision, in violation of both original input order and O-Insert's guard (lines 2322–2330).
PROVED openSupportOrder and repairedOpenReaches: the original checked trace has sole support episode 0 and reaches the exact endpoint with no withdrawals under a guard-preserving rather than root-first policy; canonical Part (2) is vacuous on this input, not a second counterexample.
PROVED forestRejectEveryMap: if a childful withdrawn registration changes between two different external root parents, the checked forest pair has no original modulo-vestigial endpoint bijection, even without requiring roots fixed.
PROVED forestInputs and forestA9: the divergent closing forests have the same external input sequence, an authenticated discard scan and native bilateral generated controls at the same generation stamps.
PROVED forestDiscipline, forestIndependent and forestUnique: both checked forest originals meet the native registration, Definition 60 and raw freshness obligations.

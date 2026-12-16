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
FALSE paper Theorem 73(2) with exact ≈ (lines 2306–2307, 1664–1667): CP5ConfluencePaperCounterexample checks two already-canonical, failure-free root-only schedules with identical inserts and distinct raw names; ambient swaps (0 1) and (1 2) satisfy literal Def. 60 (55) modulo ≃ but AB ends at 2 and BA at 1, which Lemma 56 cannot rename; native TraceIndependent instead requires ambient-exact commutation.
PROVED counterSameInputs/counterInputsCannotConverge: the ambient counterexample has the actual SameOrchestrationModuloGenerated and both UniqueRawNameInsertions witnesses, vacuous provision totality, and refutes the vestigial-tolerant exact endpoint relation under every Lemma 56 bijection.
PROVED counterSameRegistry: explicit checked native cuts and the original AB/BA rule words give literally identical endpoint registries, independently of their distinct ambient outcomes.
PROVED paperIndependence/swapEStar/nativeAB/nativeBA: the singleton swaps satisfy Defs. 33/36/37/51/60 with exact Thm 15 inverses, and their forward, inverse, and termination observations agree with the actual native L-Finish occurrences at every input; the same forward generators violate the stronger native TraceIndependent.
PROVED refutePrintedTheorem73Part2: both concrete canonical AB/BA traces satisfy the printed premises, and identity gives ≃ but no Lemma-56 bijection gives ≈; the conclusion with both observations yields Void.
FALSE Lemma 71(1) as same-state/≈ diamond: after both begins the checked adjacent A/B finishes reach ambient 2, the checked B/A swap reaches 1, and Def. 60 proves only ≃; repairs are ≈-or-exact commutation, key-bound writes with exact-enough observations (≃⇒≈), or dropping ≈ from Theorem 73(2); the stronger native TraceIndependent is unchanged.
PROVED counterConfined/everyLiftRecovers: both actual Def. 37/51 effects satisfy Def. 48 confinement and restore both state and the previous accumulator pointwise under Thm. 15; individual respect for ≈ is not mutual commutation modulo ≈.
PROVED capturedNativeForwardsRun: the chronological fold of authenticated Table-1 effect generators yields the exact projected native endpoint, without replaying control guards or assuming root-first placement.
PROVED runNativeEffectEpisodes: grouping every physical Table-1 effect occurrence by raw owner in any duplicate-free covering order gives the exact projected endpoint, using only existing TraceIndependent, even when the grouped order is not a native execution.
PROVED independentStageHasNoDependencies: after an empty well-formed origin, each native reachable iterator stage under TraceIndependent has no declared dependencies; its actual foreign provider O-Insert would reset the read table, violating Def. 60 outcome stability. Empty-program dependency-bearing episodes are not excluded.

FALSE ClosingAlignmentProducer: R15 supplies SameOrchestrationModuloGenerated, authentic A9, uniqueness and both canonical schedules, but O21 alignment would produce the refuted accepted-map endpoint (CP5L3R69ClosingAlignmentRefuted).

FALSE Thm73(2) exact original endpoints (Def.53): identical root insert/retire plus optional closed registration yields a retired reserved-key plugin only on one side, with no explaining Lemma56 map (CP5L3R69PaperEndpointRefuted); canonical/pruned endpoints are not refuted.

FALSE Thm73(1) root-first canonical form: an open registrar lawfully registers C reserving k, C is retired/removed, then root P reserves k; moving P to the front blocks C under every fresh-name choice, even if its controls are dropped (CP5L3R69PaperEndpointRefuted; O-Insert line 1281, Thm73 lines 2303–2305).
PROVED paperThm73Part1Refuted: the atomically checked open-registration trace meets Defs. 60/69, quietness, failure-freedom, well-formedness and raw uniqueness; original orchestration order and both placements form a cycle for every candidate and every permitted name bijection (Thm. 73(1), lines 2303–2305).
FALSE literal Lemma 71(2): adjacent L-Finish of 0 registers 1, then O-Insert of distinct 2 names 1 as parent; the parent premise fails if the insert goes first (O-Insert line 1281; Lemma 71(2), lines 2241–2260; this is not a root insertion).
PROVED openNotAdjacent71 and lateRootCrossingRemovalBlocked: the actual Thm. 73 trace has no eligible Lemma 71(2) pair; hoisting the late root would first have to cross a removal that frees its provision, in violation of both original input order and O-Insert's guard (lines 2322–2330).
PROVED openSupportOrder and repairedOpenReaches: the original checked trace has sole support episode 0 and reaches the exact endpoint with no withdrawals under a guard-preserving rather than root-first policy; canonical Part (2) is vacuous on this input, not a second counterexample.
PROVED nativeActiveEpisodePair: accepted support transport yields bilateral actual final Active program/undo spines without any alignment of original discarded fibers.
PROVED nativeActiveFromRight: authentic right Active lookup implies an actual left Active lookup under the inverse accepted name map without discarded metadata.
PROVED nativePairedSelectionLength: the chosen retained words for corresponding Active owners have equal length by their common actual component program.
PROVED nativeComparePeel: corresponding actual retained subruns preserve the exact renamed projection using the bilateral Active pair producer and native independence.
PROVED nativeGroupHead: peel a named owner bilaterally from two defined effect runs, with native commutation and exact ambient/row agreement at the new cut.
PROVED nativeEmptyLeft: the retained words exhaust together; support reflection and literal program length exclude a residual right head after the left empties.
PROVED nativeFoldCommon: structurally exhaust paired retained effect runs, deriving the exact renamed projection without static obligations at inactive or withdrawn names.
PROVED nativeOriginalProjectedCut: original exact ambient and ordered rows now agree under the accepted map using only the two trace bundles, existing A9, and raw uniqueness; no portable-static demand.
PROVED nativeCanonicalProjectedCut: the two actual canonical endpoints have exactly equal ambient states and renamed ordered owner tables (native ≈ effects) without O19 replay, lockstep premises or O21.
PROVED nativeProviderTransport: exact ordered projected rows and mapped Active membership suffice to transport any provider scan hit; inactive control equality is not used.
PROVED nativeOriginalProviderAgreement: every original endpoint provider scan commutes with the accepted bijection from exact native effects and support alone.
PROVED nativeOriginalGuardedAccumulator: two actual mapped Active rows store pointwise related accumulators, by original matched spines and native outcome stability.
PROVED nativeOriginalOrdinaryFiber: at any aligned static pair, actual quiet endpoint lifecycle, stable provider views and pointwise stored undo satisfy the exact renamed controls.
PROVED nativeClassifiedCanonicalAbsent: any classified closing current birth disappears after actual deletion and guard-preserving sorting, not only already-childless originals.
PROVED nativeUnclassifiedCanonicalPresent: an original resident whose exact current birth cannot be closing has actual canonical presence and preserved full control.
PROVED nativeCanonicalCurrentRetained: any actual canonical resident owns a current stamp excluded from its accepted original discard history, even without a vestigial packet.
PROVED nativeRetainedEvent: exact originating position of a non-discarded generated birth selects an actual member of the accepted retained registration word.
PROVED nativeRootRejectsClassification: unique actual root birth and a classified generated birth cannot share a raw name.
PROVED nativeMappedCurrentNotClosing: a matched root or retained generated current generation cannot map to an actual classified closing birth.
PROVED nativeCanonicalPresentForward: every actual canonical left resident has a right canonical peer at the accepted raw image, including inactive residents.
PROVED nativeCanonicalPresentBackward: every actual canonical right resident has a left canonical peer at its accepted raw preimage.
PROVED nativeOriginalGeneratedRetirement: actual paired current child residents have equal retired bits under existing A9, by matching authentic retire occurrences.
PROVED nativeOriginalRetainedGenerated: the exact retained matched child events produce component, renamed parent, retired bit, and full native lifecycle control at the original queried residents.
PROVED nativeOriginalRetainedControl: canonical presence now derives full original renamed controls for both roots and retained generated names, with no obligation to align withdrawn original entries.
PROVED nativeCanonicalControls: every mapped canonical registry query has exact renamed controls, including retired residents and absence in both directions.
PROVED nativeTheorem73Part2: guard-preserving canonical endpoints satisfy exact renamed registry/coeffect controls and native ambient/ordered-table ≈ at one Lemma 56 bijection under the existing independent canonical capital, A9, and raw uniqueness.

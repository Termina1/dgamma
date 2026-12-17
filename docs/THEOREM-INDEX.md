> This detailed theorem correspondence was moved from the project README.

# dgamma

`dgamma` is an executable Idris 2 mechanization of **“A Programming Paradigm for
Spatiotemporal Composability”** (Shi, Zhang, Cui). Runtime functions remain
computational data; laws and witnesses are erased with quantity `0`.

## Build

```sh
idris2 --build dgamma.ipkg
```

The core package contains Section 3 and the main calculus. The repaired
Theorem 73 results, refutations and applications are in the separate
[`dgamma-thm73`](../thm73.ipkg) package; see the [README build instructions](../README.md#toolchain-and-build).

## Design map

- `DGamma.Core`: equivalences and state-indexed `Undo after before` /
  `Loaded current initial` handles.
- `DGamma.Effects`: twisted composition, effect contexts, witnessed effect
  functions, tracking/recovery, generated transformation monoids and
  independence.
- `DGamma.Coeffects`: finite dependent coeffect tables, safe `get`/`set`,
  notifications, operations, isolation and interception.
- `DGamma.Unified`: explicitly finite context-tower approximation,
  observational equivalence, witnessing up to equivalence, partial-operation
  tests, and coeffect-mediated programs.
- `DGamma.Section3Context` and `DGamma.Section3ContextEffects`: guarded inverse
  limit, projection laws, effect lifting, and recovery at every observation.
- `DGamma.Section3Lemma35`, `DGamma.Section3DistinctKeys` and
  `DGamma.Section3MediatedIndependence`: operation respect and coarseness,
  distinct-key independence, and independence of mediated programs.
- `DGamma.Section3Example`: executable typed-table/notification checks plus a
  two-component effect+coeffect load/load/unload/unload scenario applying both
  base and actual-lifted recovery theorems; mediated failure also propagates.
- `DGamma.Calculus`: capability-confined dynamic per-fiber tables, declared
  dependency values, order-preserving erased-certificate normalization at
  L-Advance/L-Unload effect sources and between accumulated undos, components,
  intrinsically total committed views, name-unique registries, the four-state
  lifecycle, all ten executable rules,
  a checked proof-indexed LTS, and episode extraction.
- `DGamma.Metatheory`: executable well-formedness, raw-rule Preservation,
  whole-episode resolution structure, precise remaining recovery/ordering
  statement types, and their supporting indexed trace predicates.
- `DGamma.CalculusChecks`: dynamic-table/dependency-consumption regressions plus
  executable coverage of all ten tags, both L-Divert alternatives, stale empty
  iterators, per-yield full-state inverse exposure, bit-identical old/new
  multi-effect accumulator recovery, failure, relied/L-Unload ordering,
  recovery, and removal.
- `DGamma.CP3`: finite-host Lemmas 68–72/Theorem 73 interfaces, including
  activation-stamped parent-local surviving-registration trees, exact
  historical external-root coupling, and endpoint equivalence modulo inert
  vestigial generations from deleted closing episodes. Equation-53 accumulator
  controls compare pointwise ambient values and complete ordered bindings,
  never erased `OwnedTable` certificates (CP4 Finding #12). Pushed
  accumulators canonicalize each callback input by construction, so this
  all-input relation remains compositional without adding equality dictionaries
  to the public control family.
- `DGamma.CP4AccumulatorControlChecks`: proof-distinct accumulator/table
  certificates with identical runtime observations, plus a concrete non-vacuous
  `FiberControlRelated` witness under the Finding-12 relation and the rejected
  old exact-state obligation retained as a diagnostic.
- `DGamma.CP4Support`: registration-rank preservation and rank descent for the
  combined parent/precedence support relation.
- `DGamma.CP4SupportSolution`: constructive fixed-point, soundness, minimality,
  and uniqueness proofs for the executable Definition-67 support closure; it
  exports the accepted Lemma-68 proof.
- `DGamma.CP4ParentSafety`: forward preservation of child-retirement
  provenance; every current non-retired child has a still-open parent.
- `DGamma.CP4SupportQuiescence`: repaired trace-indexed Definition-69 evidence,
  proof-producing actual-boundary validation, and the derived endpoint
  Active-table totality invariant used by Lemma 70.
- `DGamma.CP4SupportActive`: both directions between the runtime Active
  predicate and one unfolding of the Definition-67 support equation at a
  quiet, failure-free endpoint.
- `DGamma.CP4Lemma70`: constructive fixed-point assembly of Lemma 70 from
  Lemma 68, parent safety, and repaired Definition 69.
- `DGamma.CP4ProgressBound`: approved Theorem-66 continuation-bound repair
  infrastructure, including proof that every evaluator rule preserves the
  repaired premise under the declared-program bound.
- `DGamma.CP4ProgressFinite`, `DGamma.CP4ProgressReliance`, and the
  `DGamma.CP4ProgressUnloading*` modules: finite precedence accessibility,
  reflection of a true reliance guard into a concrete precedence successor,
  isolated Reloading/Active clauses, and the total well-founded unloading
  descent.
- `DGamma.CP4ProgressNoDeadlockFinal`: exact lifecycle scan and the proved
  Theorem-66 no-deadlock core `progressNoDeadlockAt`.
- `DGamma.CP4ProgressPotential` and `DGamma.CP4ProgressStep*`: executable
  same-target lifecycle potential, its proved `K + 4` interval upper bound,
  and checked strict-decrease frames for all five lifecycle action forms.
- `DGamma.CP4ProgressNumeric`, `DGamma.CP4ProgressPrecedence`, and
  `DGamma.CP4ProgressProof`: amortized Equation-61 induction, lifecycle
  preservation of precedence acyclicity, and the complete constructive
  `progressTheoremProof` assembly.
- `DGamma.CP4ProgressChecks`: old-shape overlong-continuation countermodel,
  repaired-premise rejection, and a positive checked Reloading witness.
- `DGamma.CP4DeletionFrameCore` and `DGamma.CP4DeletionFrame*`: relational
  soundness of actual-forward effect generators and checked frames for O-Insert,
  all ten Table-1 tags, including both empty/effectful L-Finish, explicit and
  landing L-Divert, L-Iter, L-Raise, and accumulator-driven L-Unload branches;
  `actualTransitionEffectFrame` is the exhaustive checked aggregate.
- `DGamma.CP4DeletionControl*`: executable Lemma-57 control frames showing that
  deleting an Inactive leaf preserves active-provider targets, committed
  capability resolution, and reliance; all five lifecycle action forms remain
  raw- and checked-applicable through an indexed multi-leaf deletion plan.
  `DGamma.CP4DeletionControlOrchestration` proves the complementary O-Insert,
  O-Retire, and O-Remove applicability frames through the same plan. Its
  `OrchestrationOutsideDeletionPlan` records both owner exclusion and the extra
  child-O-Insert parent exclusion, so all retained action classes now have a
  checked plan-level replay theorem. `DGamma.CP4DeletionRetainedAction` derives
  those certificates per original boundary: fresh insertion gives owner
  exclusion, disciplined parent-yield provenance excludes an Inactive R parent,
  and the complement of exact generation ownership handles every non-insertion
  action. `CP4DeletionPostCloseFold`, `CP4DeletionWithdrawalJoin`, and
  `CP4DeletionTheorem` now thread these results through both dependent filters
  and complete Lemma 72.
  `DGamma.CP4DeletionControlChecks` supplies a nonempty checked L-Finish replay.
  `DGamma.CP4DeletionPlanBuilder` scans the final live generation environment,
  skips historical generations and later raw-name reissues, constructs the
  indexed Inactive-leaf plan, and projects actor-outside certificates. Scanner
  uniqueness proves the public `CurrentGenerationOutside` premise supplies the
  stronger pointwise actor-outside certificate the plan requires;
  `checkedLifecycleAfterCurrentRegisteredPlan` integrates that bridge with the
  proved all-lifecycle control replay theorem.
  `DGamma.CP4DeletionInactiveInvariant` proves every current exact R generation
  remains Inactive across the full checked trace from the generation-indexed
  no-episode premise. `DGamma.CP4DeletionPlanSuccess`
  proves the builder's checked plan exists from the exact
  `CurrentRegisteredInactiveLeaves` boundary invariant and proves leaf deletion
  cannot create children. `DGamma.CP4DeletionPlanBoundary` combines inactivity
  and scanner uniqueness. `DGamma.CP4DeletionChildlessInvariant` proves the
  remaining generation-indexed `CurrentRegisteredChildless` property by forward
  induction from `RegistrationDiscipline`, well-formed parent closure, and exact
  `NoRegisteredEpisode` evidence; `reachedDisciplinedBoundaryGivesDeletionPlan`
  now derives the complete current-R plan without a hand-supplied boundary fact.
- `DGamma.CP4DeletionGenerationChecks`,
  `DGamma.CP4DeletionGenerationScan`,
  `DGamma.CP4DeletionGenerationBounds`,
  `DGamma.CP4DeletionGenerationUnique`,
  `DGamma.CP4DeletionGenerationFilter`,
  `DGamma.CP4DeletionFilterSuccess`, `DGamma.CP4DeletionPremiseSplit`,
  `DGamma.CP4DeletionSkeleton`, and `DGamma.CP4DeletionSkeletonSuccess`:
  Finding-8 checked reuse countermodel,
  a total proof-producing scanner, proved birth-before-current-ordinal,
  live-name-uniqueness, and key/stamp-name coherence invariants, decidable
  exact-generation deletion
  predicates, and a total
  `Maybe` keep/delete/replay constructor for every finite trace. The old raw-name
  filter provably deletes a later root reissue, while the repaired `(name,
  birth ordinal)` filter preserves it; registrations born in the selected
  episode are proved unable to delete any prefix action. The constructor
  returns `Nothing` precisely at a kept action that fails in the smaller state.
  `GenerationReplayReady` packages exact retained `fireNamed` successes, and
  `generationReplayReadyGivesFilterSuccess` proves the executable filter itself
  returns `Just` (with selected-episode and suffix specializations).
  `DGamma.CP4DeletionReadiness` proves both structural readiness inductions:
  `selectedEpisodeRetainedReplayGivesReadiness` and
  `registeredGenerationRetainedReplayGivesReadiness` thread exact deletion
  decisions and survivor endpoints from one record-saturated retained-head
  interface. `DGamma.CP4RuntimeBindings` proves the exhaustive eight-action
  `transportApplyActionAcrossRuntimeSnapshot` keystone: evaluator tags and exact
  ambient/ordered-binding results are invariant under changes to erased
  uniqueness certificates; `DGamma.CP4RuntimeBindingsChecks` pins that rationale
  with separately defined singleton certificates. `DGamma.CP4DeletionPlanRuntime`
  proves the matching dependent plan reindexing theorem across exact ordered
  bindings, preserving every Inactive/childless leaf, every actor-outside
  certificate, and the final target binding list without proof irrelevance.
  `DGamma.CP4DeletionPlanComplete` strengthens
  the canonical current-R leaf builder with the erased converse: every current
  exact R generation occurs in the plan, and derives that complete plan directly
  from the public reached/discipline/no-episode premises.
  `DGamma.CP4DeletionEmptyTableInvariant` proves from public exact-generation
  no-episode evidence that every current R table stays empty across the checked
  trace. `DGamma.CP4DeletionPlanEmpty` constructively identifies every plan leaf
  with a current R generation using the plan's outside projection, thereby
  deriving `EmptyTableInactivePlan`; `DGamma.CP4DeletionPlanEffects` then proves
  that erasing the complete plan preserves exact ambient/ordered-table effects
  without registry extensionality. `DGamma.CP4DeletionSelectedDeletedPlan`,
  `DGamma.CP4DeletionSelectedDeletedCore`,
  `DGamma.CP4DeletionSelectedDeletedOrchestration`, and
  `DGamma.CP4DeletionSelectedDeletedDispatch` propagate the selected replay
  boundary across every deleted R orchestration head. Fresh O-Insert prepends an
  empty Inactive leaf, idempotent O-Retire updates the exact leaf, and O-Remove
  drops it; all three keep the survivor fixed while transporting complete plans
  across ordered runtime bindings rather than equating uniqueness proofs.
  `DGamma.CP4DeletionCommuteCore` proves exact ordered-binding commutation for
  distinct insert/delete, replace/delete, and delete/delete updates.
  `DGamma.CP4DeletionPlanCommute` lifts those laws through an indexed leaf plan:
  retained insertions, parent-preserving replacements, and deletions commute
  through the whole plan, while a deleted actor's exact occurrence is removed
  from the plan. The additional `retireExactActorInInactivePlan` fold handles
  the evaluator's legal idempotent re-retirement of an exact deleted leaf. All
  results compare runtime bindings only and transport the dependent tail rather
  than equating `UniqueKeys` proof terms. Their strong boundary forms also prove
  exact preservation of plan actors; exact removal proves the dropped actor is
  outside the new plan and all distinct leaves survive.
  `DGamma.CP4DeletionBoundaryPlan` lifts those actor facts to complete current-R
  plans across retained insertion/replacement/removal and exact deleted removal,
  with generation environments updated in lockstep.
  `DGamma.CP4DeletionNoEpisodeReplay`
  proves the suffix retained-head frame for all eight actions at a current-R
  plan boundary and names `NoEpisodeReplayBoundary` at this exact runtime
  representation. The boundary now coherently owns the complete current-R plan
  (not a separate side invariant), and runtime plan transport preserves its
  exact actor list as erased metadata. `DGamma.CP4DeletionBoundaryDeleted`
  proves the exhaustive deleted-head preservation theorem: birth bounds exclude
  O-Insert, no-episode evidence excludes L-Begin, Inactive leaves exclude the
  other lifecycle actions, and exact O-Retire/O-Remove preserve the boundary.
  `DGamma.CP4DeletionBoundaryRetained` proves all retained head forms.
  O-Insert/O-Retire/O-Remove commute registry updates through the plan. The five
  lifecycle cases use rule-specific exact one-leaf comparisons plus the shared
  `lifecycleActionThroughInactivePlan` fold, preserving callback results,
  lifecycle controls, complete actor coverage, ambient state, and ordered
  bindings without proof irrelevance. Both exhaustive orchestration and
  lifecycle dispatchers are closed. `DGamma.CP4DeletionSuffixFold` now performs
  the dependent whole-trace no-selected-episode suffix induction, constructing
  its generation scan, concrete-filter readiness, and final complete boundary
  simultaneously. `DGamma.CP4DeletionSelectedEffectCore` starts the selected
  quotient with an accumulator-indexed effect boundary: checked L-Begin proves
  the base against the untouched survivor, and every selected installed step
  preserves that boundary when its lifecycle action is erased.
  `DGamma.CP4DeletionSelectedEffectForeign` then proves the foreign half of the
  Lemma-71 diamond: the corrected actual map runs on the related survivor, its
  ordered-table output matches target recovery, and a later checked-control
  proof can package the next boundary without repeating commutation.
  `DGamma.CP4DeletionSelectedBoundary` combines that effect relation with a
  complete current-R plan, an ordered selected-exempt control skeleton against
  the plan target, and checked well-formedness. The skeleton retains exact
  registry domain/order (hence R absence); its selected cell keeps component,
  parent, and retirement exact while allowing the erased lifecycle to differ.
  A separate erased certificate retains the survivor's exact clean-Inactive
  selected cell, which is required by provider and reliance scans and is
  preserved by every foreign action.
  Outside-control agreement is now derived from this one coherent invariant.
  `DGamma.CP4DeletionSelectedOwn` combines scanner stamp coherence with the
  public selected/R exclusion, commutes every selected installed replacement
  through the complete plan, and preserves that ordered skeleton while the
  survivor skips the action. The selected recovery dispatcher now also proves
  retirement stability for all possible interior L-Advance/L-Divert/L-Leave
  heads, so `deletedSelectedInstalledHeadPreservesEpisodeBoundary` remains
  exhaustive under the stronger boundary. `DGamma.CP4DeletionSelectedForeignControlCore`
  proves the first control-rebuild layer: lookup presence, parent presence,
  ordered provision-disjointness, no-child, retirement/Inactive observations,
  and foreign retirement are invariant across the skeleton. The remaining
  `DGamma.CP4DeletionSelectedForeignOrchestration` uses those frames to rebuild
  all three retained orchestration rules (O-Insert/O-Retire/O-Remove), preserves
  the ordered skeleton, proves checked well-formed targets, and joins each target
  to the already-transposed Definition-60 output.
  `DGamma.CP4DeletionSelectedForeignLifecycleCore` begins the retained lifecycle
  half with an ordered runtime/control source relation, a saturated structural
  guard frame, and proved lifecycle-result constructors for L-Begin, empty
  L-Finish, L-Raise, L-Divert, L-Leave, and reset-to-Inactive L-Unload. Successful
  effectful L-Advance composes through the named
  `pushLocalUndoRuntimeRelated` keystone.
  `DGamma.CP4DeletionSelectedForeignLifecycleAnchorCore`,
  `DGamma.CP4DeletionSelectedForeignLifecycleAnchorEndpoint`,
  `DGamma.CP4DeletionSelectedForeignLifecycleAnchorTrace`, and
  `DGamma.CP4DeletionSelectedForeignLifecycleAnchorOpen` split the retained
  lifecycle anchor proof into its two honest cases. Closed consumers expose the
  exact Definition-65 edge rejected by `NoDependentClosingEpisode`; an
  open-at-quiescence consumer uses protocol-rank acyclicity plus Lemma 70 and
  pairwise provision uniqueness to exclude an Inactive selected provider.
  Occurrence location, installed-prefix splitting, and component preservation
  across checked traces are constructive and proof-irrelevance-free.
  `DGamma.CP4DeletionSelectedForeignLifecycleFrame` consumes either anchor to
  construct the same saturated ordered guard frame without registry equality.
  `DGamma.CP4DeletionSelectedForeignLifecycleGuards` folds those source cells
  into exact first-provider and complete `resolveView` equality for every owner
  dependency, retaining executable registry scan order rather than replacing it
  by lookup extensionality.
  `DGamma.CP4DeletionSelectedForeignLifecycleReplayCore` fixes the common
  concrete replay result (raw step, checked step, and next ordered controls) and
  projects every saturated source relation back to the selected-exempt skeleton.
  `DGamma.CP4DeletionSelectedForeignLifecycleBegin` now inhabits that result for
  L-Begin: it transports the exact dependent target view, reconstructs the
  survivor's declared continuation/identity accumulator, proves Preservation,
  and replaces both ordered foreign controls.
  `DGamma.CP4DeletionSelectedForeignLifecycleDivert` does the same for retained
  L-Divert: exact ordered target resolution preserves the stale-target guard,
  related accumulators/views become related Unloading controls, and the real
  survivor transition is checked by Preservation.
  `DGamma.CP4DeletionSelectedForeignLifecycleLeave` reconstructs retained
  L-Leave analogously from related Active controls: the saturated ordered target
  scan preserves the stale-target guard, both cells enter related Unloading
  controls, and Preservation supplies the checked survivor step.
  `DGamma.CP4DeletionSelectedForeignLifecycleUnload` transfers the false
  reliance guard, executes the survivor's own related accumulator on its actual
  ambient/table input, resets both controls to the common Inactive outcome, and
  proves the concrete survivor step checked. Ambient/table comparison remains
  correctly owned by the already-transposed effect layer.
  The anchor's closed/open eliminations, Lemma-70 endpoint bridge, occurrence
  splitting, and installed component transport are proved.
  `DGamma.CP4DeletionSelectedForeignLifecycleAnchorClassify` now gives every
  exact retained lifecycle occurrence its action-specific installed point
  (after L-Begin, before every other lifecycle rule) and scans forward to the
  first close rather than inspecting the raw final installed bit. A closing
  branch reconstructs the exact located activation even across later
  close/reopen or remove/reinsert reuse. `SelectedUnloadRelianceAnchor` records
  the critical alternative at the selected episode's own L-Unload source, so a
  later selected activation or reused raw endpoint is never assumed Inactive.
  The `DGamma.CP4DeletionSelectedForeignLifecycleAnchorReliance*` split proves
  the missing stays-installed exclusion: intrinsic committed views, current
  well-formedness, and pairwise provision uniqueness identify any selected
  provider candidate with the owner's committed provider; resolution constancy
  then contradicts the selected L-Unload reliance guard. The split is an
  elaboration-performance boundary only. `DGamma.CP4DeletionSelectedForeignLifecycleProviderFrame`
  joins that evidence with the closed/open precedence alternatives (including
  Lemma 70) and constructs the same saturated ordered guard frame without raw
  endpoint identity or registry equality.
  `DGamma.CP4DeletionSelectedForeignLifecycleAdvanceOutcome` factors the
  selected boundary through its generated transformation and instantiates the
  repaired Equation-55 outcome clause. The concrete L-Advance module then
  reconstructs empty finish/divert, exact-error raise, and every successful
  finish/iter/landing-divert survivor; yielded inverse equivalence composes via
  `pushLocalUndoRuntimeRelated`. The split
  `DGamma.CP4DeletionSelectedForeignLifecycleAdvanceDispatch*` modules project
  failure-aware outcome agreement to those concrete evaluator branches, and
  `DGamma.CP4DeletionSelectedForeignLifecycleDispatch` is the exhaustive
  five-rule provider-evidence dispatcher. Deleted R O-Insert/O-Retire/O-Remove
  heads now preserve the selected boundary and derived empty-table invariant.
  `DGamma.CP4DeletionRelationalBoundary` is the primary selected-to-suffix
  interface: it relates the actual survivor to the complete plan target by
  ordered effects and an ordered control skeleton with extensional accumulators.
  The former exact snapshot boundary
  embeds as a specialization, but selected recovery is never strengthened to
  function/proof equality. `selectedUnloadClosesEffectBoundary` identifies the
  boundary model's handle with checked L-Unload's handle and closes exact
  post-episode effect agreement with the untouched survivor.
  `DGamma.CP4DeletionRelationalSuffixFold` proves the simultaneous relational
  suffix induction; its deleted heads are unconditional and retained heads
  consume the explicit `RelationalActionReplayer`. The new relational action
  core proves ordered lookup/edit/guard algebra, the lifecycle-source module
  derives exact provider/target/reliance observations from effect plus control
  relations, and `DGamma.CP4DeletionRelationalActionOrchestration` now inhabits
  the replayer for O-Insert/O-Retire/O-Remove; all lifecycle tags are now
  replayed constructively as well. The located-episode splitter
  derives the episode/suffix generation scans and restricts both no-R-episode
  and repaired Definition-69 evidence without new public premises.
  `DeletionTraceSkeleton` integrates those proofs with both dependent filters;
  `deletionReplayReadyGivesTraceSkeleton` is its non-`Maybe` proof-driven
  assembly and runs both executable filters through their exact success
  theorems. `assembleDeletionResult` proves final record construction from
  exactly the three remaining endpoint invariants.
- `DGamma.CP4RecoveryAccumulator`, `DGamma.CP4RecoveryTrace`, the selected-step
  recovery modules, `DGamma.CP4RecoveryForeignCommute`,
  `DGamma.CP4RecoveryReplay`, and `DGamma.CP4TerminalRecovery`: complete
  constructive Theorem-61 recovery and Corollary-62 terminal recovery.
  L-Begin establishes the normalized identity base; every selected installed
  branch recovers its source (including conditional-law L-Advance), foreign
  generated transformations commute across the accumulator, and simultaneous
  temporal induction assembles the exact full-effect `ForeignReplay` result
  without function extensionality.
- `DGamma.CP4ResolutionCoherence`: complete Theorem-64 assembly from the proved
  whole-episode resolution structure and Corollary-62 terminal recovery.
- `DGamma.CP4IndependenceNonVacuity`, `DGamma.CP4RestrictionChecks`, and
  `DGamma.CP4FailureOutcomeChecks`: Finding-7 order-preserving Definition-60
  restriction, reverse-order old/new/actual regression, and nonempty repaired
  `TraceIndependent` / `PrefixRecoveryIndependent` witnesses. Finding #13 also
  retains exact L-Raise errors in Equation-55 outcome agreement; a two-error
  countermodel inhabits the rejected old premise, refutes endpoint controls,
  and is rejected by the repaired premise, while a genuinely failing singleton
  trace constructively satisfies the repair.
- `DGamma.CP4TotalityChecks`: checked foreign-interleaving countermodel to the
  old uninterrupted Definition-69 reading plus a genuinely total positive
  interleaving regression.
- `DGamma.CP3StatementChecks`: checked positive/negative proposition-shape
  regressions, including the delay/divert/delete/reopen activation-episode pair.
- `DGamma.CP3VestigialChecks`: checked 23/18 and 27/18 no-O-Remove schedules,
  complete public Theorem-73 premise chains, and live-provider rejection.

`Pointwise` equality is used for functions rather than assuming function
extensionality.

## `StepEffect` author obligation

A successful step's recovery law is exact on the canonical evaluator domain.
For `runStepEffect capability before = Right (after, undo)`, an author must prove

```text
normalizeLocal provision before = before ->
undo (normalizeLocal provision after) = before
```

The precondition is not optional bookkeeping: public callbacks can otherwise be
called with proof-distinct, noncanonical erased table certificates. L-Advance
and Definition 60 always construct `before` by one
`restrictOwnedPreservingOrder`; `restrictedLocalCanonical`,
`advanceSourceStepRecovery`, and `yieldedInverseStepRecovery` discharge the
precondition. `pushLocalUndoRecoversStep` proves that composed LIFO accumulators
continue to feed canonical sources to every older undo.

## Paper correspondence

“Stated” means the proposition is present as an Idris `Type`, but no inhabitant
is exported. It is not a postulate and cannot be used as a proof.

| Paper | Idris name | Status |
|---|---|---|
| Def 1 | `DGamma.Effects.Twisted`, `twisted`, `twistedUnit` | proved/executable; monoid laws proved pointwise |
| Def 2 | `EffectContext` | executable |
| Def 3 | `track` | executable |
| Thm 4 | `trackProjection` | proved |
| Thm 5 | `trackUnit*`, `trackComposition*` | proved pointwise |
| Def 6 | `recover` | executable |
| Thm 7 | `recoverTracked` | proved |
| Def 8 | `EffFn`, `EffStar`, `Applied`, `Undo` | executable; witnesses erased |
| Def 9 | `diamond` | executable |
| Thm 10 | `diamondAssociative*`, `diamond*Unit*`, `embedTwisted*` | both monoid clauses and unconditional homomorphism proved pointwise |
| Thm 11 | `diamondStar`, `etaStar`, `fromTwistedStar` | proved |
| Def 12 | `effect` | executable |
| Thm 13 | `effectPreservesDiamond*` | proved on every forward/inverse field, pointwise |
| Thm 14 | `effectForwardProjection`, `effectInverseProjection` | proved |
| Thm 15 | `effectUndoCurrent`, `effectUndoAccumulatorFormula`, `effectLiftWitnessIff` | exact state/formula/soundness and uniform-inverse iff proved pointwise |
| Thm 16 | `reverseActual`, `reverseActualRecovery`, `actualLifoEveryIntermediateProof` | actual lifted accumulator carried through every reverse boundary; current-state and recovery invariant proved |
| Def 17 | `Generator`, `Transformation`, `runTransformation` | executable inductive generated monoid |
| Lem 18(1) | `generatorsSettleCommutation` | proved |
| Lem 18(2) | `diamondDoesNotEnlarge`, `diamondDoesNotEnlargeProof` | proved by embedding generated transformations into `JointTransformation` |
| Def 19 | `Independent`, `PairwiseIndependent` | exact executable/proof interface |
| Thm 20 | `forwardAcross`, `withdrawAcross`, `theorem20EveryIntermediateProof`, `outOfLIFOProof` | both equations for every intermediate `u`, plus later-inverse stability, proved |
| Cor 21 | `Permutation`, `anyPermutationRecoveryProof` | proved for every adjacent-swap permutation |
| Def 22 | `Binding`, `UniqueKeys`, `CoeffectContext`, `lookupBinding` | executable finite dependent partial function; duplicate domains unrepresentable |
| Def 23 | `get`, `setFresh`, `CoeffectApplied`, `CoeffectUndo` | executable; successful set returns an indexed witnessed **partial** key-deleting undo |
| Def 24 | `CoeffectOperation`, `OperationResultsRelated`, `CoeffectInterface`, `LiftedUndo`, `liftOperation` | partial inverses, witnesses, observational laws/outcomes, and witness-carrying runtime table lift mechanized |
| Def 25 | `CoeffectSpec`, `UniqueKeys`, `satisfies` | executable intrinsically unique finite set/decidable predicate |
| Def 26 | `Notification`, `notify` | executable; activation/deactivation facts proved |
| Def 27 | `Realisation`, `recoverRealisation`, `inPlaceRecovery`, `derivedRecoveryDiscardsChild` | both distinct recovery algorithms executable and proved |
| Def 28 | `RealmEmbedding`, unique-map `Assoc`, `IsoContext` | executable; default key-to-realm map injective and overrides duplicate-free |
| Def 29 | `IsoSetResult`, `isoUndoValid`, `isoGet`, `isoSet`, `isolateRealisation` | indexed partial set/inverse; certificate proves dependency-table projection recovery (non-table fields preserved by smart constructor) |
| Def 30 | `MetadataMonoid`, `InterContext`, `InterSpec` | context and unique interception specification executable; laws erased |
| Def 31 | `InterSetResult`, `interUndoValid`, `interGet`, `interSet`, `interceptRealisation` | indexed partial set/inverse; certificate proves provider-table projection recovery (ambient metadata preserved by smart constructor) |
| Def 32 | [`GammaInfinity`, `packGamma`, `gammaCurrent`, `gammaAccumulator`, `gammaCoeffects`](../src/DGamma/Section3Context.idr), [`liftEffect`, `liftForwardEquation`, `liftInverseEquation`, `liftedUndoRecovery`](../src/DGamma/Section3ContextEffects.idr) | guarded inverse limit with coherent maps; projections, lifting and recovery proved at every finite observation. `noUnrestrictedFold` rules out unrestricted endomaps for an inhabited total type with Boolean coeffects |
| Def 33 | `MaybeRelated`, `TableRelated`, `StateRelated` | mechanized; equivalence laws proved |
| Def 34 | `OperationSuite`, `FixedInverseStep`, `YieldedInverseStep`, `runTest`, `Indistinguishable` | executable tests observe both fixed-inverse respect and dynamically yielded-inverse relatedness |
| Lem 35 | [`operationsRespectIndistinguishability`, `coarsestRespectedEquivalence`, `indistinguishabilityEquivalence`](../src/DGamma/Section3Lemma35.idr) | both parts proved for fixed- and yielded-inverse tests; reflexivity suffices for coarseness and follows from the paper’s equivalence premise. `unrestrictedCoarsenessRefuted` rules out arbitrary relations |
| Def 36 | `MapRespects`, `MapsRelated` | mechanized |
| Def 37 | `RelResult`, `RelEffStar`, `fromEffStar` | executable/witnessed |
| Lem 38 | `relDiamond`, `RelEffectStack`, `relPushStack` | **partial**: relational composition/accumulator soundness proved; full transport of every Section 3.1 theorem not claimed |
| Def 39 | `PartialTransformation`, `OperationsIndependent`, `LiftedOperationsIndependent` | partial generated monoids, commutation up to equivalence, inverse/outcome stability mechanized |
| Thm 40 | `KeyedOperationSuite`, `distinctKeysIndependent`, [`theorem40DistinctKeysIndependent`](../src/DGamma/Section3DistinctKeys.idr) | proved for distinct dependent-table keys: generated partial transformations commute on ordered bindings and preserve the other operation’s yielded inverse and outcome |
| Def 41 | `Mediated`, `runMediated`, `failurePropagates` | executable partial continuation tree; operation failure remains failure |
| Thm 42 | `MediatedIndependenceTheorem`, [`theorem42MediatedIndependence`](../src/DGamma/Section3MediatedIndependence.idr) | proved using Thm 40 and interface-wide `sharedKeysCommutative`: partial transformations commute and yielded inverses remain pointwise equivalent, including for outcome-dependent continuations |
| Def 43 | `Component`, `OwnedTable`, `componentDependencies`, `componentProvisions` | executable; provider tables are dynamic fiber state and intrinsically confined to declared provisions |
| Def 44 | `Parent`, `Fiber`, `View`, `freshFiber` | executable; fibers own dynamic tables and views are intrinsically total on the exact dependency list |
| Def 45 | `Registry`, `SystemState`, `activeCoeffects`, `providerOf` | executable; registry names and coeffect keys are intrinsically unique |
| Def 46 | `targetFiber`, `targetAt`, `quietFiber`, `quiet` | executable |
| Def 47 | `Registration`, `registration`, `registrationYieldTag`, `RegistrationProtocol`, `ParentRegistrationYield` | **explicit finite-host representation/over-approximation**: a step carries an optional deterministic catalog tag; theorem traces tie child O-Insert/O-Retire to that exact nonempty iterator stage while the evaluator remains unchanged. Because O-Insert does not consume the source head, one tagged head may license several fresh child names, unlike one literal Def-47 application; strict per-component ranks and per-child retirement retain the support argument |
| Def 48 | `DepValues`, `LocalState`, `StepEffect`, `resolveCommittedValues`, `restrictedLocalCanonical`, `advanceSourceStepRecovery` | executable capability confinement: a step reads exactly declared dependency values and mutates only ambient world plus its own provision-confined table; optional registration metadata does not widen local mutation; exact recovery is required on the canonical restricted-source domain, with the precondition discharged for every evaluator source |
| Def 49 | `Lifecycle`, `installed`, `committed` | executable four-state lifecycle with outcomes |
| Def 50 | `relied`, `reliedOnBy` | executable |
| Def 51–52 | `StepEffect`, `componentProgram`, `applyAction` L-Iter/L-Finish/L-Divert/L-Raise cases, `pushLocalUndoRecoversStep`, `pushLocalUndoRuntimeRelated`, `interUndoNormalizationRuntimeIdentity` | executable finite failing iterator with per-step exact recovery witnesses on canonical restricted sources and a proved canonical composed-accumulator chain; accumulators normalize before and after each captured undo, making the canonical evaluator domain explicit while preserving reachable behavior; the two-step old/new runtime regression remains bit-identical; recursive/infinite iterators are not represented |
| Def 53 | `RuleTag`, `Action`, `applyAction`, `checkedApplyAction`, `Transition`, `fire`, `Transitions`, `EpisodePrefix`, `ClosedEpisode`, `episodes` | ten-rule evaluator; proof traces are checked for Def-58 targets; episode types require L-Begin left boundaries and L-Unload right boundaries |
| Lem 54–57 | `VestigialEndpointGeneration`, `vestigialEndpointGeneration`, `InactiveLeafDeletionPlan`, `checkedLifecycleAfterInactivePlan`, structural rule inventory/equivariance/registration facts | **partial**: the exact Lemma-57 inert endpoint shape is executable and live fibers are proved unable to inhabit it. Its control-applicability direction is proved constructively for every lifecycle rule through an indexed multi-leaf deletion plan (target/capability/reliance guards plus checked replay); the converse operational clauses and Lemmas 54–56 are not separately complete |
| Def 58 | `registryWellFormed`, `wellFormed`, `viewBindingsInvariant` | executable decision procedure; committed views require installed providers **and matching provider-table keys**, plus parent, disjointness, and acyclicity checks |
| Thm 59 | `preservationTheorem`, `preservationTheoremProof`, `checkedTransitionTargetValid`, `applyActionDeterministic` | raw invariant preservation proved by exhaustive rule dispatch; checked target admission and same-action determinism separately proved |
| Def 60 | `EffectStateRelated`, `ReachableSuffix`, `IteratorStage`, `iteratorStageEffect`, `iteratorStageOutcome`, `IteratorStageOutcome`, `IteratorOutcomeAgreement`, `TraceEffectGenerator`, `TraceEffectTransformation`, `runTraceEffectTransformation`, `restrictOwnedPreservingOrder`, `restrictOwnedPreservingOrderIdempotent`, `yieldedInverseStepRecovery`, `IteratorYieldAgreement`, `TraceIndependent`, `PrefixRecoveryIndependent`, `singletonTraceIndependent`, `strengthenedRelationRejectsOrderMismatch`, `oldFailurePremiseAccepted`, `repairedFailurePremiseRejected`, `divergentFailuresBreakControl`, `agreeingFailureTraceIndependent` | **Native independence interface; CP4 Finding #13 statement repair, re-review required.** `TraceIndependent` has stronger exactness and replay requirements, on a different generator family: it includes historical rule maps and anchors iterator stages at actual L-Advance occurrences, whereas printed Def. 60 starts at every inserted iterator, including wholly dormant ones (1865–1885). Findings #7/#9/#10/#11/#12 preserve evaluator order, normalization, exact rows, canonical recovery and runtime accumulator controls. The repaired Eq. (55) test also retains exact L-Raise errors: a two-error countermodel refutes the old control claim, while the repair rejects it and admits a failing singleton trace |
| Thm 61 | `AccumulatorHandle`, `AccumulatorModel`, `selectedAdvanceAccumulatorRecovery`, `selectedInstalledAccumulatorStep`, `foreignAccumulatorStep`, `accumulatorReplayAlongSegment`, `foreignReplayInitialRelated`, `recoveryExactnessTheorem`, `recoveryExactnessTheoremProof` | **proved for native exact recovery**, with `PrefixRecoveryIndependent` on the checked episode prefix and the actual accumulator application: L-Begin supplies the normalized identity base, and installed-trace induction constructs exact full-effect `ForeignReplay` using the canonical local recovery law. Not a proof from the paper's observational Def. 51 alone; see [the Unit recovery gap](../PAPER-FINDINGS.md#exact-tables-can-diverge-even-with-no-ambient-state) |
| Cor 62 | `terminalRecoveryTheorem`, `terminalRecoveryTheoremProof`, `ClosingAccumulatorResult`, `appendOwnReplay`, `raiseMapIsIdentity`, `foreignReplayEmpty` | **proved for native exact terminal recovery**, with `TraceIndependent` on the complete checked closed episode: Theorem 61 runs on the maximal installed body, and checked L-Unload appends the actual accumulator application with its exact full-effect frame. Not the printed observational-recovery claim |
| Thm 63 | `beginSatisfactionTheorem`, `unloadGuardTheorem`, `InstallationEvolution`, `ProviderContainsConsumer`, `extractContainingProviderEpisode`, `providerValueConstantTrace`, `orderingTheorem`, `orderingTheoremProof` | **proved**: selects the same-global-trace provider episode, proves both strict boundaries, constant consumer resolution, and constant provider value; `AlignedTransitions` is the explicit dictionary-alignment premise |
| Thm 64 | `advanceStructureTheorem`, `abortDivertStructureTheorem`, `resolutionStructureTheoremProof`, `resolutionCoherenceTheorem`, `resolutionCoherenceFromTerminalRecovery`, `resolutionCoherenceTheoremProof` | **proved**: Equation 59, whole-episode resolution structure, Corollary-62 terminal recovery, and dependent final packaging are all constructive |
| Def 65 | `precedesFiber`, `PrecedenceEdge`, `PrecedencePath`, `PrecedenceAcyclic` | executable finite precedence graph and precise acyclicity premise |
| Thm 66 | `ProgressResult`, `progressTheorem`, `progressTheoremProof`, `actorTraceEquation61`, `progressNoDeadlockAt`, `lifecycleTracePrecedenceAcyclic`, `continuationsBoundedBy`, `transitionPreservesContinuationsBoundedBy`, `progressCounterAligned`, `UnboundedProgressTheorem`, `unboundedProgressAliasCounterexample`, `progressAliasCounterexample`, `progressCounterContinuationRejected`, `repairedContinuationPremisePositive` | **proved on the approved repaired alias; repaired shape awaits end-of-CP4 re-review**: every lifecycle rule strictly consumes the same-target potential, each target change contributes a fresh `K + 4` interval, lifecycle traces preserve program/continuation bounds and precedence acyclicity, and finite unloading descent proves no-deadlock. The old continuation shape remains constructively refuted at `K=0`; the repaired premise rejects that countermodel and `AlignedTransitions` restores the paper's single global equality discipline. |
| Def 67 | `SupportEdge`, `SupportPath`, `supportClause`, `supportSet`, `isSupported` | executable bounded least-support computation; Equation 62 includes both precedence and immediate-parent edges |
| Lem 68 | `ReachedFromEmpty`, `RegistrationProtocol`, `RegistrationProvenance`, `ParentRegistrationYield`, `SupportWellFoundedResult`, `supportWellFoundedTheorem`, `supportWellFoundedTheoremProof` | **proved (finite specialization)**: reached-trace provenance preserves strict protocol ranks for every registration; parent and precedence edges strictly increase rank, so their union is well founded. The executable bounded support closure is a fixed point, is contained in every Boolean solution, and contains every solution by well-founded rank induction, hence the Definition-67 solution is unique. Legal post-remove raw-name reissue remains allowed. The finite host's documented one-source-head/many-name over-approximation remains unchanged |
| Def 69 | `TransitionComponentTotal`, `TraceComponentsTotal`, `ActiveFiberProvidesAll`, `buildCertifiedActionTrace`; rejected diagnostic `UninterruptedComponentTotalOnProvision` | **CP4 statement repair; re-review required**: totality ranges over actual checked actor boundaries in an interleaved trace. Every reached Active row at those boundaries contains its declared provisions. This does not quantify over every hypothetical activation as printed Def. 69 does (2214–2220). The old uninterrupted `ProgramFinishes` reading is retained only to type the committed countermodel |
| Lem 70 | `SupportMatchesActive`, `RegistrationDiscipline`, `supportAtQuiescenceTheorem`, `supportAtQuiescenceTheoremProof`, `reachedActiveFibersProvideAll`, `reachedNonRetiredChildParentOpen` | **proved; repaired statement awaits end-of-CP4 re-review**: actual Active-table totality follows from repaired trace-indexed Definition 69; child-retirement provenance keeps every non-retired child's parent open; quiescence and failure-freedom make the runtime Active predicate a Definition-67 fixed point; Lemma 68 uniqueness identifies it pointwise with executable support |
| Lem 71 | `activationEffectTransposition`, `SelectedEffectReplayBoundary`, `foreignStepTransposesSelectedEffectBoundary`, `selectedStepPreservesEffectReplayBoundary` | **partial, native**: generated-monoid commutation at selected-episode boundaries and checked foreign-step transposition feed Lemma 72, not a standalone proof of the printed lemma. For (1), the AB/BA ambient pair refutes exact equality and ≈, not ≃. For (2), a literal non-root insert can lose its parent guard when moved earlier despite all-probe Def. 60 independence for guarded Def. 47 registration ([`adjacentParentGuardHypotheses`](../research/DGamma/CP5L3R69PaperEndpointRefuted.idr#L1135-L1142)). See the [placement and ambient witnesses](../PAPER-FINDINGS.md) |
| Lem 72 | `deletionTheorem`, `DGamma.CP4DeletionTheorem.deletionTheoremProof`, `postCloseSuffixFold`, `currentRegisteredWithdrawableFromTrace`, `relationalBoundaryGivesEndpointEvidence` | **proved**: the unchanged public theorem is inhabited. The selected episode and complete post-close suffix are folded with executable generation filtering; selected removal/rebegin and clean endpoints discharge the selected-static quotient; exact generated retirement occurrences are joined to scanner suffixes to prove current-generation withdrawal; endpoint effects, outside-R controls, and withdrawal are packaged into `DeletionResult`. |
| Thm 73(1), printed placement | [`paperThm73Part1Refuted`](../research/DGamma/CP5L3R69PaperEndpointRefuted.idr#L1081-L1083), [`openDef60`](../research/DGamma/CP5L3R69PaperEndpointRefuted.idr#L685-L690), [`openRegistrationGuardFailures`, `openRegistrationRetiresDraw`](../research/DGamma/CP5L3R69PaperEndpointRefuted.idr#L1440-L1452) | The checked command-order, registration-scope and root-first constraints are incompatible. Separately, both all-probe Def. 60 laws hold for the guarded single-registrar family: Def. 47 requires a fresh draw, a present parent and no conflicting declared key, and yields O-Retire of the registered fiber. See also the separate [Unit Part (1) table-domain refutations](../PAPER-FINDINGS.md#exact-tables-can-diverge-even-with-no-ambient-state) |
| Thm 73(2), as printed | [`refutePrintedTheorem73Part2`](../research/DGamma/CP5ConfluencePaperCounterexampleRefutation.idr); [`refutePrintedUnitPart2`, `PaperPart2TableDomains` refutations](../research/DGamma/CP5Def60UnitTheoremCounterexample.idr) | **refuted** even for already canonical inputs: the AB/BA ambient pair satisfies printed Def. 60 but not ≈ under any renaming. The Unit witnesses contain closed episodes; they refute the reading where both originals reduce by (1) and the reductions must agree (2354–2363), not the canonical-inputs-only reading. They also expose the exact-recovery gap in Def. 51 |
| Thm 73, native order-free repair | [`theorem73ConfluenceOrderFree`, `theorem73CanonicalFormOrderFree`](../research/DGamma/CP5Theorem73.idr) | **proved** under native `TraceIndependent`: a least licensed guard-checked word, and confluence with one Lemma-56 renaming (≃ after certified Lemma-57 leaf pruning; ≈ with exact ambient and ordered rows on the originals). [`AllPremiseSchedule`](../research/DGamma/AllPremiseSchedule.idr#L189-L203) applies both public entries through [`AllPremiseConfluence`](../research/DGamma/AllPremiseConfluence.idr#L90-L113). [`R220OrderFreeNonVacuity`](../research/DGamma/R220OrderFreeNonVacuity.idr#L64-L86) calls the core to which the public confluence entry is definitionally aliased; [`R220Part1NonVacuity`](../research/DGamma/R220Part1NonVacuity.idr#L34-L53) calls the Part (1) core rather than the public wrapper |
| Thm 73(1), native determinism | [`theorem73CanonicalFormOrderFreeDeterministic`](../research/DGamma/CP5Theorem73.idr#L243-L292) | **proved** for the two orientations of one matched pair under native `TraceIndependent`, not for the printed or exact constructors. [`R220PaperDeterminismNonVacuity`](../research/DGamma/R220PaperDeterminismNonVacuity.idr#L36-L89) calls public Part (1) and native determinism on R214/R220 |
| Thm 73(2), ambient-silent repair | [`theorem73ConfluenceOrderFreeSilent`](../research/DGamma/CP5Theorem73Reached.idr#L122-L140) | **proved** on the reached native traces with no ambient writes and exact local undo: certified pruned controls and exact ambient and ordered rows on the originals. No independence premise |
| Thm 73, interpretation-relative Def. 60 wrappers | [`theorem73ConfluenceOrderFreePrinted`](../research/DGamma/CP5Theorem73Reached.idr), [`theorem73CanonicalOrderFreePrinted`](../research/DGamma/CP5Theorem73ReachedPart1.idr) | **proved** with native exact local undo and ambient silence. `PrintedTapeIndependent` certifies the Eq. (54)–(55)-shaped laws for a supplied evaluator and continuation equivalence, neither tied to native stage semantics. `stageEquivalence` need not be Def. 51's behavioural equivalence; the proofs do not need these witnesses. Part (2) retains exact ambient and observes rows up to key equivalence; Part (1) keeps exact rows. [`R220ReachedPrintedApplication`](../research/DGamma/R220ReachedPrintedApplication.idr#L32-L38) and [`R220ReachedPrintedCanonical`](../research/DGamma/R220ReachedPrintedCanonical.idr#L44-L46) call the public wrappers on R214/R220 with split callbacks, not atomic Def. 47 registration |
| Def 47/60, R214/R220 registration | [`pairAtomicDef60Refuted`](../research/DGamma/R220Def60Applications.idr#L116-L126), [`pairAtomicSharedDrawCommuteRefuted`](../research/DGamma/R220Def60Applications.idr#L132-L143), [`disjointProvisionsStillShareDraw`](../research/DGamma/R220Def60Applications.idr#L160-L177), [`licensedPairSplitCallbackLaws`](../research/DGamma/R220Def60Applications.idr#L35-L52) | **atomic independence refuted**: actor 4's O-Insert reserves `toySpecA`, blocking actor 0's registering yield at every draw. Under the all-legal-draw, guarded partial-map reading of Eqs. (54)–(55) with the Def. 47 primitive, two registering families that can admit the same fresh name at a suitable probe are not independent, even with disjoint provisions: the yielded retirement and foreign insertion do not commute. Resolving the draw before fixing the function in (54) can avoid this particular obstruction but still includes the resolved O-Insert and its yielded O-Retire, so the R214/R220 declared-key refutation survives with the actual distinct draws. The retained laws apply only to split callbacks, omitting Def. 47's O-Insert and O-Retire from the iterator forward and inverse. See the [fresh-draw clarification](../PAPER-FINDINGS.md#4-clarify-the-scope-of-fresh-draw-quantification) |
| Thm 73, exact Def. 19 repair | [`theorem73ConfluenceOrderFreeExact`](../research/DGamma/CP5Theorem73Exact.idr), [`theorem73CanonicalOrderFreeExact`](../research/DGamma/CP5Theorem73ExactCanonical.idr) | **proved** without ambient silence, using native exact local undo plus a faithful total-callback interpretation: physical realization and observation, compatible cursors and paired undo readback, and common initial and probe coordinates. Part (1) also needs total left physical forwards and uniform native readback and builds its own closing-free seed and least licensed word. [`R220ExactConfluenceNonVacuity`](../research/DGamma/R220ExactConfluenceNonVacuity.idr#L254-L284) and [`R220ExactPart1EndpointsNonVacuity`](../research/DGamma/R220ExactPart1EndpointsNonVacuity.idr#L60-L93) call the published entries on R214/R220 |
| Thm 73 (former production candidate) | `RegistrationActivation`, `SurvivingRegistration`, `DeletedClosingRegistration`, `VestigialEndpointGeneration`, `RegistrationGenerationBijection`, `RegistrationEventMatch`, `RegistrationTraceCorrespondence`, `ExternalRootBirthCorrespondence`, `RegistrationCorrespondenceByGeneration`, `CurrentEndpointRenaming`, `SystemEquivalentByRenamingModuloVestigial`, `CanonicalRegistrationCorrespondence`, `ConfluenceResult`, `confluenceTheorem` | **refuted as stated** in [`dgamma-thm73`](../thm73.ipkg) (`research/DGamma/CP5L3R16ConfluenceCandidateRefuted`: the A9-fixed map pairs programs of lengths 2 and 1; no map choice and no births-only matching premise repairs it), kept byte-identical in `src/DGamma/CP3.idr` as a negative control. Historical status before refutation — statement submitted for round-10 review, finite specialization: surviving births are matched by activation-local parent positions; discarded births carry later `L-Unload parent` evidence and are stamped separately. Current generation coupling bijects only non-vestigials. Final effects remain exact under renaming, controls are exact on non-vestigial domains, and every unmatched present name must be a retired/clean-Inactive/empty-table/childless/unsupported discarded generation. Full public-premise checks cover fresh choice, cross-parent interleaving, the earlier 24/18 activation reset, and paper-normal no-O-Remove 23/18 and 27/18 vestigial endpoints; all were revalidated after Finding #10 strengthened `EffectStateRelated`, while the separate renamed-table endpoint field remains structurally unchanged. A supported ServiceA provider is rejected as vestigial. Removed historical-root permutation is still rejected. Constructive deletion/sorting and general endpoint assembly remain unproved |

**Theorem 73 review status.** Two adversarial rounds: [round 1](../review-thm73-round1.md)
was **REJECT** on claim wording, with no P1 finding against the theorems;
[round 2](../review-thm73-round2.md) was **ACCEPT-WITH-NOTES**, with the notes
now applied. The remaining caveats are the scopes spelled out in
[`PAPER-FINDINGS.md`](../PAPER-FINDINGS.md): native independence, exact local
undo, interpretation-relative printed wrappers, and representation conditions.
The vacuity pass found the positive theorems non-vacuous on the published
instances, though the exact Def. 19 instances do not exercise `physicalClose`
because their alphabet has no L-Unload.

The repaired Theorem 73 results are in [`dgamma-thm73`](../thm73.ipkg). They
require `SameOrchestrationModuloGenerated` and order-free
`GeneratedOrchestrationPaired` under the same birth bijection. Besides external
commands and historical births, the inputs supply a current endpoint bijection
with live-root fixation and two-way current-generation matching, except for
trace-certified vestiges (present, retired, cleanly Inactive, empty table,
childless and unsupported, with a discarded current birth). That is structural
correspondence, not an assumption of equal endpoint effects or full controls.
[`registrationTreesCorrespondRefuted`](../research/DGamma/CP5Theorem73BareCounterexample.idr)
rejects deriving trees before accounting for generated controls;
[`fullWordInputDerivationRefuted`](../research/DGamma/CP5Theorem73FaithfulBareCounterexample.idr)
shows that even full chronological word equality under a single raw-name map
and `RegistrationsTaken` cannot replace birth-compatible input agreement. See
[`PAPER-FINDINGS.md`](../PAPER-FINDINGS.md#what-the-mechanization-proves) for details.

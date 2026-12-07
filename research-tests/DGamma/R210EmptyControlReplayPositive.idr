module DGamma.R210EmptyControlReplayPositive

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP3Support
import DGamma.CP4Support
import DGamma.CP4SupportSolution
import DGamma.CP4SupportQuiescence
import DGamma.CP4RecoveryEffectRespect
import DGamma.CP4DeletionSelectedForeignLifecycleAnchorEndpoint
import DGamma.Metatheory
import DGamma.Unified
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R23CorrectedInternalFixturePositive
import DGamma.R39RelationalMapAlgebraPositive
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Distinct from the R45 child fixture: two roots of the R23 genuinely
||| empty-program, empty-key component. Actor 2 never installs.
public export
r210EmptyState : Nat -> SystemState Nat R23Key R23Value Unit Unit
r210EmptyState Z = MkSystemState () emptyContext
r210EmptyState (S Z) = MkSystemState ()
  (insertBinding @{r23NameEq} 1 (freshFiber r23Component Root) emptyContext Refl)
r210EmptyState (S (S Z)) = MkSystemState ()
  (insertBinding @{r23NameEq} 2 (freshFiber r23Component Root)
    (insertBinding @{r23NameEq} 1 (freshFiber r23Component Root) emptyContext Refl) Refl)
r210EmptyState (S (S (S Z))) = MkSystemState ()
  (replaceBinding @{r23NameEq} 1
    (setFiberLifecycle (freshFiber r23Component Root) (Reloading [] id EmptyView))
    (insertBinding @{r23NameEq} 2 (freshFiber r23Component Root)
      (insertBinding @{r23NameEq} 1 (freshFiber r23Component Root) emptyContext Refl) Refl))
r210EmptyState (S (S (S (S Z)))) = MkSystemState ()
  (replaceBinding @{r23NameEq} 2 (retireFiber (freshFiber r23Component Root))
    (replaceBinding @{r23NameEq} 1
      (setFiberLifecycle (freshFiber r23Component Root) (Reloading [] id EmptyView))
      (insertBinding @{r23NameEq} 2 (freshFiber r23Component Root)
      (insertBinding @{r23NameEq} 1 (freshFiber r23Component Root) emptyContext Refl) Refl)))
r210EmptyState (S (S (S (S (S _))))) = MkSystemState ()
  (replaceBinding @{r23NameEq} 1
    (setFiberLifecycle (freshFiber r23Component Root) (Active id EmptyView))
    (replaceBinding @{r23NameEq} 2 (retireFiber (freshFiber r23Component Root))
      (replaceBinding @{r23NameEq} 1
      (setFiberLifecycle (freshFiber r23Component Root) (Reloading [] id EmptyView))
      (insertBinding @{r23NameEq} 2 (freshFiber r23Component Root)
      (insertBinding @{r23NameEq} 1 (freshFiber r23Component Root) emptyContext Refl) Refl))))

public export
0 r210Root1 : Transition (r210EmptyState 0) (r210EmptyState 1)
r210Root1 = Fired r23NameEq r23KeyEq (OInsert 1 Root r23Component) OInsertTag Refl

public export
0 r210Root2 : Transition (r210EmptyState 1) (r210EmptyState 2)
r210Root2 = Fired r23NameEq r23KeyEq (OInsert 2 Root r23Component) OInsertTag Refl

public export
0 r210Opening1 : Transition (r210EmptyState 2) (r210EmptyState 3)
r210Opening1 = Fired r23NameEq r23KeyEq (LBegin 1) LBeginTag Refl

public export
0 r210Retire2 : Transition (r210EmptyState 3) (r210EmptyState 4)
r210Retire2 = Fired r23NameEq r23KeyEq (ORetire 2) ORetireTag Refl

public export
0 r210Finish1 : Transition (r210EmptyState 4) (r210EmptyState 5)
r210Finish1 = Fired r23NameEq r23KeyEq (LAdvance 1) LFinishTag Refl

public export
0 r210EmptyPrefix : Transitions (r210EmptyState 0) (r210EmptyState 2)
r210EmptyPrefix = MoreTransitions r210Root1 (MoreTransitions r210Root2 NoTransitions)

public export
0 r210EmptyTrace : Transitions (r210EmptyState 0) (r210EmptyState 5)
r210EmptyTrace = appendTransitions r210EmptyPrefix
  (MoreTransitions r210Opening1 (MoreTransitions r210Retire2 (MoreTransitions r210Finish1 NoTransitions)))

public export
0 r210EmptyAligned : AlignedTransitions Nat R23Key Unit Unit R23Value r23NameEq r23KeyEq r210EmptyTrace
r210EmptyAligned = AlignedStep (OInsert 1 Root r23Component) OInsertTag Refl _
  (AlignedStep (OInsert 2 Root r23Component) OInsertTag Refl _
    (AlignedStep (LBegin 1) LBeginTag Refl _
      (AlignedStep (ORetire 2) ORetireTag Refl _
        (AlignedStep (LAdvance 1) LFinishTag Refl _ AlignedEnd))))

public export
0 r210EmptyDiscipline : RegistrationDiscipline r23Protocol r23NameEq r210EmptyTrace
r210EmptyDiscipline = RegistrationDisciplineStep r210Root1 _ (Z ** Refl)
  (RegistrationDisciplineStep r210Root2 _ (Z ** Refl)
    (RegistrationDisciplineStep r210Opening1 _ ()
      (RegistrationDisciplineStep r210Retire2 _ ()
        (RegistrationDisciplineStep r210Finish1 _ () RegistrationDisciplineEnd))))

0 r210EmptyTotal : {before, afterState : SystemState Nat R23Key R23Value Unit Unit} ->
  (trace : Transitions before afterState) -> TraceComponentsTotal r23NameEq r23KeyEq trace
r210EmptyTotal NoTransitions = TraceComponentsTotalEnd
r210EmptyTotal (MoreTransitions step rest) = TraceComponentsTotalStep step rest
  (\fiber, found, active, key, member => case key of _ impossible) (r210EmptyTotal rest)

0 r210EmptyRelated : (left, right : EffectState Nat R23Key R23Value Unit) ->
  EffectStateRelated r23KeyEq left right
r210EmptyRelated (MkEffectState () leftTables) (MkEffectState () rightTables) =
  MkEffectStateRelated Refl (\selected => trans (empty (leftTables selected)) (sym (empty (rightTables selected))))
  where
    0 empty : (table : CoeffectContext R23Key R23Value) -> bindings table = []
    empty (MkCoeffectContext [] _) = Refl
    empty (MkCoeffectContext (Bind key _ :: _) _) = case key of _ impossible

0 r210EmptyTransformationRespects :
  {before, afterState : SystemState Nat R23Key R23Value Unit Unit} ->
  {trace : Transitions before afterState} -> {actor : Nat} ->
  (transformation : TraceEffectTransformation Nat R23Key Unit Unit R23Value actor trace) ->
  PartialMapsRelated (EffectStateEquivalence r23KeyEq)
    (runTraceEffectTransformation transformation) (runTraceEffectTransformation transformation)
r210EmptyTransformationRespects TraceIdentity related = PartialDefined related
r210EmptyTransformationRespects (TraceGenerator generator) related =
  replayTraceGeneratorMapRespects r23KeyEq generator related
r210EmptyTransformationRespects (TraceCompose after before) {x} {y} related =
  r39PartialMapsRelatedCompose {keyEq = r23KeyEq}
    (r210EmptyTransformationRespects after) (r210EmptyTransformationRespects before) related

0 r210EmptyMapsCommute :
  (left, right : PartialMap (EffectState Nat R23Key R23Value Unit)) ->
  PartialMapsRelated (EffectStateEquivalence r23KeyEq) left left ->
  PartialMapsRelated (EffectStateEquivalence r23KeyEq) right right ->
  PartialCommute (EffectStateEquivalence r23KeyEq) left right
r210EmptyMapsCommute left right leftRespects rightRespects origin =
  commuteAt left right leftRespects rightRespects origin (left origin) (right origin) Refl Refl

  where
    0 undefinedRight :
      {result : Maybe (EffectState Nat R23Key R23Value Unit)} ->
      PartialRelated (EffectState Nat R23Key R23Value Unit) (EffectStateRelated r23KeyEq) Nothing result ->
      result = Nothing
    undefinedRight PartialUndefined = Refl

    0 bothDefined :
      {first, second : EffectState Nat R23Key R23Value Unit} ->
      {leftResult, rightResult : Maybe (EffectState Nat R23Key R23Value Unit)} ->
      PartialRelated (EffectState Nat R23Key R23Value Unit) (EffectStateRelated r23KeyEq) (Just first) leftResult ->
      PartialRelated (EffectState Nat R23Key R23Value Unit) (EffectStateRelated r23KeyEq) (Just second) rightResult ->
      PartialRelated (EffectState Nat R23Key R23Value Unit) (EffectStateRelated r23KeyEq) leftResult rightResult
    bothDefined (PartialDefined firstRelated) (PartialDefined secondRelated) =
      PartialDefined (r210EmptyRelated _ _)

    0 commuteAt :
      (left, right : PartialMap (EffectState Nat R23Key R23Value Unit)) ->
      PartialMapsRelated (EffectStateEquivalence r23KeyEq) left left ->
      PartialMapsRelated (EffectStateEquivalence r23KeyEq) right right ->
      (origin : EffectState Nat R23Key R23Value Unit) ->
      (leftResult, rightResult : Maybe (EffectState Nat R23Key R23Value Unit)) ->
      left origin = leftResult -> right origin = rightResult ->
      PartialRelated (EffectState Nat R23Key R23Value Unit) (EffectStateRelated r23KeyEq)
        (partialCompose left right origin) (partialCompose right left origin)
    commuteAt left right leftRespects rightRespects origin Nothing Nothing leftRuns rightRuns =
      rewrite rightRuns in rewrite leftRuns in PartialUndefined
    commuteAt left right leftRespects rightRespects origin Nothing (Just afterRight) leftRuns rightRuns =
      rewrite rightRuns in rewrite leftRuns in
      rewrite undefinedRight (replace
        {p = \output => PartialRelated (EffectState Nat R23Key R23Value Unit) (EffectStateRelated r23KeyEq) output (left afterRight)}
        leftRuns (leftRespects (r210EmptyRelated origin afterRight))) in PartialUndefined
    commuteAt left right leftRespects rightRespects origin (Just afterLeft) Nothing leftRuns rightRuns =
      rewrite rightRuns in rewrite leftRuns in
      rewrite undefinedRight (replace
        {p = \output => PartialRelated (EffectState Nat R23Key R23Value Unit) (EffectStateRelated r23KeyEq) output (right afterLeft)}
        rightRuns (rightRespects (r210EmptyRelated origin afterLeft))) in PartialUndefined
    commuteAt left right leftRespects rightRespects origin (Just afterLeft) (Just afterRight) leftRuns rightRuns =
      rewrite rightRuns in rewrite leftRuns in bothDefined
        (replace {p = \output => PartialRelated (EffectState Nat R23Key R23Value Unit) (EffectStateRelated r23KeyEq) output (left afterRight)}
          leftRuns (leftRespects (r210EmptyRelated origin afterRight)))
        (replace {p = \output => PartialRelated (EffectState Nat R23Key R23Value Unit) (EffectStateRelated r23KeyEq) output (right afterLeft)}
          rightRuns (rightRespects (r210EmptyRelated origin afterLeft)))

0 r210EmptyIndependent :
  {before, afterState : SystemState Nat R23Key R23Value Unit Unit} ->
  {trace : Transitions before afterState} -> TraceIndependent Nat R23Key Unit Unit R23Value r23KeyEq trace
r210EmptyIndependent = MkTraceIndependent
  (\left, right, distinct, leftT, rightT => r210EmptyMapsCommute
    (runTraceEffectTransformation leftT) (runTraceEffectTransformation rightT)
    (r210EmptyTransformationRespects leftT) (r210EmptyTransformationRespects rightT))
  (\left, right, distinct, stage, foreign, origin => stable stage
    (runTraceEffectTransformation foreign) origin (runTraceEffectTransformation foreign origin) Refl)
  where
    0 stable : {actor : Nat} ->
      (stage : IteratorStage Nat R23Key Unit Unit R23Value actor trace) ->
      (foreign : PartialMap (EffectState Nat R23Key R23Value Unit)) ->
      (origin : EffectState Nat R23Key R23Value Unit) ->
      (observed : Maybe (EffectState Nat R23Key R23Value Unit)) ->
      foreign origin = observed -> IteratorOutcomeStableUnder r23KeyEq stage foreign origin
    stable stage foreign origin Nothing exact = rewrite exact in ()
    stable stage foreign origin (Just moved) exact = rewrite exact in
      iteratorStageOutcomeRelated r23KeyEq stage moved origin (r210EmptyRelated moved origin)

public export
0 r210EmptyBundle : ReplayInvariantBundle Nat R23Key Unit Unit R23Value r23Protocol r23NameEq r23KeyEq r210EmptyTrace
r210EmptyBundle = MkReplayInvariantBundle r210EmptyAligned r210EmptyDiscipline Refl Refl Refl Refl Refl
  (r210EmptyTotal r210EmptyTrace) r210EmptyIndependent provenance protocolRanked parentRanks
  (disciplinedEndpointPrecedenceAcyclic r23Protocol r23NameEq r23KeyEq (r210EmptyState 5) reached r210EmptyDiscipline)
  (supportCombinedWellFounded r23Protocol r23NameEq (r210EmptyState 5) protocolRanked parentRanks)
  (deletionPremisesGiveSupportMatchesActive r23Protocol r23NameEq r23KeyEq (r210EmptyState 0) (r210EmptyState 5)
    r210EmptyTrace r210EmptyAligned r210EmptyDiscipline Refl Refl Refl Refl (r210EmptyTotal r210EmptyTrace))
  where
    0 reached : ReachedFromEmpty Nat R23Key Unit Unit R23Value r23NameEq r23KeyEq (r210EmptyState 5)
    reached = MkReachedFromEmpty (r210EmptyState 0) r210EmptyTrace r210EmptyAligned Refl Refl
    0 provenance : RegistrationProvenance r23Protocol r23NameEq r210EmptyTrace
    provenance = registrationDisciplineProvenance r23Protocol r23NameEq r210EmptyTrace r210EmptyDiscipline
    0 protocolRanked : RegistryProtocolRanked r23Protocol r23NameEq (r210EmptyState 5)
    protocolRanked = reachedRegistryProtocolRanked r23Protocol r23NameEq r23KeyEq reached provenance
    0 parentRanks : RegistryParentRanksIncrease r23Protocol r23NameEq (r210EmptyState 5)
    parentRanks = reachedRegistryParentRanksIncrease r23Protocol r23NameEq r23KeyEq reached provenance

public export
0 r210EmptyUnique : UniqueRawNameInsertions Nat R23Key Unit Unit R23Value r23NameEq r23KeyEq r210EmptyTrace
r210EmptyUnique = MkUniqueRawNameInsertions (\selected, leftParent, rightParent, leftComponent, rightComponent, left, right =>
  injective (trans (position selected (locatedActionOrdinal left) (rawInsertionNameAtLocated Nat R23Key Unit Unit R23Value r210EmptyTrace selected leftParent leftComponent left))
    (sym (position selected (locatedActionOrdinal right) (rawInsertionNameAtLocated Nat R23Key Unit Unit R23Value r210EmptyTrace selected rightParent rightComponent right)))))
  where
    0 position : (selected, ordinal : Nat) -> rawInsertionNameAt Nat R23Key Unit Unit R23Value ordinal r210EmptyTrace = Just selected -> S ordinal = selected
    position selected Z exact = justInjective exact
    position selected (S Z) exact = justInjective exact
    position selected (S (S Z)) exact = case exact of Refl impossible
    position selected (S (S (S Z))) exact = case exact of Refl impossible
    position selected (S (S (S (S Z)))) exact = case exact of Refl impossible
    position selected (S (S (S (S (S later))))) exact = case exact of Refl impossible

public export
0 r210EmptyCursor : O19ReachedCursor Nat R23Key Unit Unit R23Value r23Protocol r23NameEq r23KeyEq r210EmptyTrace
r210EmptyCursor = o19InitialCursor r23NameEq r23KeyEq r23Protocol r210EmptyTrace r210EmptyBundle r210EmptyUnique

||| Positive sealed A/O on the same initial cursor, with a nonempty actual
||| Finish suffix. Retire2 is external here, not a purported attached body.
public export
0 r210EmptyRetireReplay :
  (diamond : LocalRelationalDiamond Nat R23Key Unit Unit R23Value r23NameEq r23KeyEq r210Opening1 r210Retire2 **
    (result : AdjacentSwapResult Nat R23Key Unit Unit R23Value r23Protocol r23NameEq r23KeyEq
      (cursorTrace r210EmptyCursor) r210EmptyPrefix r210Opening1 r210Retire2
      (MoreTransitions r210Finish1 NoTransitions) diamond **
      (NonEmptyFiniteAdjacentSwapDerivation Nat R23Key Unit Unit R23Value r23Protocol r23NameEq r23KeyEq
         (cursorTrace r210EmptyCursor) (swappedTrace result),
       UniqueRawNameInsertions Nat R23Key Unit Unit R23Value r23NameEq r23KeyEq (swappedTrace result),
       lookupFiber @{r23NameEq} 2 (registry (r210EmptyState 2)) = Just (freshFiber r23Component Root))))
r210EmptyRetireReplay = o19AdvanceActivationControl r23NameEq r23KeyEq r23Protocol r210EmptyCursor
  r210EmptyPrefix r210Opening1 r210Retire2 (MoreTransitions r210Finish1 NoTransitions) Refl
  (PaperBeginStep Refl Refl) LocalRetire Refl (\same => case same of Refl impossible) (freshFiber r23Component Root) Refl

public export
0 r210EmptyReachedCursor : O19ReachedCursor Nat R23Key Unit Unit R23Value r23Protocol r23NameEq r23KeyEq r210EmptyTrace
r210EmptyReachedCursor = case r210EmptyRetireReplay of
  (diamond ** (result ** (chain, unique, found))) =>
    o19CursorFromProduced r210EmptyCursor (diamond ** (result ** (chain, unique)))

module DGamma.R211ThreeActorCoreReplayPositive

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

import DGamma.CP5O19UntouchedCoreSpike
import DGamma.CP5O19SurfaceSpike
import Data.List.Elem
import DGamma.CP5O19ExpandedCartesianSpike
import DGamma.CP5O19OneSidedColumnsSpike
import DGamma.CP5O19ReachedDecompositionSpike
import DGamma.CP5O19PhysicalOriginSpike
import DGamma.CP5O19ReplayObservationSpike
import Data.Fin

%default total
%unbound_implicits off

||| Three separately registered empty-key roots, then their three actual
||| checked activation episodes. Actor 3 is outside the selected pair.
public export
r211State : Nat -> SystemState Nat R23Key R23Value Unit Unit
r211State point = MkSystemState () (select point)
  where
    cut0 : Registry Nat R23Key R23Value Unit Unit
    cut0 = emptyContext
    cut1 : Registry Nat R23Key R23Value Unit Unit
    cut1 = insertBinding @{r23NameEq} 1 (freshFiber r23Component Root) cut0 Refl
    cut2 : Registry Nat R23Key R23Value Unit Unit
    cut2 = insertBinding @{r23NameEq} 2 (freshFiber r23Component Root) cut1 Refl
    cut3 : Registry Nat R23Key R23Value Unit Unit
    cut3 = insertBinding @{r23NameEq} 3 (freshFiber r23Component Root) cut2 Refl
    cut4 : Registry Nat R23Key R23Value Unit Unit
    cut4 = replaceBinding @{r23NameEq} 1 (setFiberLifecycle (freshFiber r23Component Root) (Reloading [] id EmptyView)) cut3
    cut5 : Registry Nat R23Key R23Value Unit Unit
    cut5 = replaceBinding @{r23NameEq} 1 (setFiberLifecycle (freshFiber r23Component Root) (Active id EmptyView)) cut4
    cut6 : Registry Nat R23Key R23Value Unit Unit
    cut6 = replaceBinding @{r23NameEq} 2 (setFiberLifecycle (freshFiber r23Component Root) (Reloading [] id EmptyView)) cut5
    cut7 : Registry Nat R23Key R23Value Unit Unit
    cut7 = replaceBinding @{r23NameEq} 2 (setFiberLifecycle (freshFiber r23Component Root) (Active id EmptyView)) cut6
    cut8 : Registry Nat R23Key R23Value Unit Unit
    cut8 = replaceBinding @{r23NameEq} 3 (setFiberLifecycle (freshFiber r23Component Root) (Reloading [] id EmptyView)) cut7
    cut9 : Registry Nat R23Key R23Value Unit Unit
    cut9 = replaceBinding @{r23NameEq} 3 (setFiberLifecycle (freshFiber r23Component Root) (Active id EmptyView)) cut8
    select : Nat -> Registry Nat R23Key R23Value Unit Unit
    select Z = cut0
    select (S Z) = cut1
    select (S (S Z)) = cut2
    select (S (S (S Z))) = cut3
    select (S (S (S (S Z)))) = cut4
    select (S (S (S (S (S Z))))) = cut5
    select (S (S (S (S (S (S Z)))))) = cut6
    select (S (S (S (S (S (S (S Z))))))) = cut7
    select (S (S (S (S (S (S (S (S Z)))))))) = cut8
    select _ = cut9

public export
0 r211Edge : (position : Fin 9) -> Transition (r211State (finToNat position)) (r211State (S (finToNat position)))
r211Edge FZ = Fired r23NameEq r23KeyEq (OInsert 1 Root r23Component) OInsertTag Refl
r211Edge (FS FZ) = Fired r23NameEq r23KeyEq (OInsert 2 Root r23Component) OInsertTag Refl
r211Edge (FS (FS FZ)) = Fired r23NameEq r23KeyEq (OInsert 3 Root r23Component) OInsertTag Refl
r211Edge (FS (FS (FS FZ))) = Fired r23NameEq r23KeyEq (LBegin 1) LBeginTag Refl
r211Edge (FS (FS (FS (FS FZ)))) = Fired r23NameEq r23KeyEq (LAdvance 1) LFinishTag Refl
r211Edge (FS (FS (FS (FS (FS FZ))))) = Fired r23NameEq r23KeyEq (LBegin 2) LBeginTag Refl
r211Edge (FS (FS (FS (FS (FS (FS FZ)))))) = Fired r23NameEq r23KeyEq (LAdvance 2) LFinishTag Refl
r211Edge (FS (FS (FS (FS (FS (FS (FS FZ))))))) = Fired r23NameEq r23KeyEq (LBegin 3) LBeginTag Refl
r211Edge (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))) = Fired r23NameEq r23KeyEq (LAdvance 3) LFinishTag Refl

public export
0 r211Trace : Transitions (r211State 0) (r211State 9)
r211Trace = (MoreTransitions (r211Edge FZ) (MoreTransitions (r211Edge (FS FZ)) (MoreTransitions (r211Edge (FS (FS FZ))) (MoreTransitions (r211Edge (FS (FS (FS FZ)))) (MoreTransitions (r211Edge (FS (FS (FS (FS FZ))))) (MoreTransitions (r211Edge (FS (FS (FS (FS (FS FZ)))))) (MoreTransitions (r211Edge (FS (FS (FS (FS (FS (FS FZ))))))) (MoreTransitions (r211Edge (FS (FS (FS (FS (FS (FS (FS FZ)))))))) (MoreTransitions (r211Edge (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))) NoTransitions)))))))))

0 r211CarrierTotal : {before, afterState : SystemState Nat R23Key R23Value Unit Unit} ->
  (trace : Transitions before afterState) -> TraceComponentsTotal r23NameEq r23KeyEq trace
r211CarrierTotal NoTransitions = TraceComponentsTotalEnd
r211CarrierTotal (MoreTransitions step rest) = TraceComponentsTotalStep step rest
  (\fiber, found, active, key, member => case key of _ impossible) (r211CarrierTotal rest)

0 r211CarrierRelated : (left, right : EffectState Nat R23Key R23Value Unit) ->
  EffectStateRelated r23KeyEq left right
r211CarrierRelated (MkEffectState () leftTables) (MkEffectState () rightTables) =
  MkEffectStateRelated Refl (\selected => trans (empty (leftTables selected)) (sym (empty (rightTables selected))))
  where
    0 empty : (table : CoeffectContext R23Key R23Value) -> bindings table = []
    empty (MkCoeffectContext [] _) = Refl
    empty (MkCoeffectContext (Bind key _ :: _) _) = case key of _ impossible

0 r211CarrierTransformationRespects :
  {before, afterState : SystemState Nat R23Key R23Value Unit Unit} ->
  {trace : Transitions before afterState} -> {actor : Nat} ->
  (transformation : TraceEffectTransformation Nat R23Key Unit Unit R23Value actor trace) ->
  PartialMapsRelated (EffectStateEquivalence r23KeyEq)
    (runTraceEffectTransformation transformation) (runTraceEffectTransformation transformation)
r211CarrierTransformationRespects TraceIdentity related = PartialDefined related
r211CarrierTransformationRespects (TraceGenerator generator) related =
  replayTraceGeneratorMapRespects r23KeyEq generator related
r211CarrierTransformationRespects (TraceCompose after before) {x} {y} related =
  r39PartialMapsRelatedCompose {keyEq = r23KeyEq}
    (r211CarrierTransformationRespects after) (r211CarrierTransformationRespects before) related

0 r211CarrierMapsCommute :
  (left, right : PartialMap (EffectState Nat R23Key R23Value Unit)) ->
  PartialMapsRelated (EffectStateEquivalence r23KeyEq) left left ->
  PartialMapsRelated (EffectStateEquivalence r23KeyEq) right right ->
  PartialCommute (EffectStateEquivalence r23KeyEq) left right
r211CarrierMapsCommute left right leftRespects rightRespects origin =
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
      PartialDefined (r211CarrierRelated _ _)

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
        leftRuns (leftRespects (r211CarrierRelated origin afterRight))) in PartialUndefined
    commuteAt left right leftRespects rightRespects origin (Just afterLeft) Nothing leftRuns rightRuns =
      rewrite rightRuns in rewrite leftRuns in
      rewrite undefinedRight (replace
        {p = \output => PartialRelated (EffectState Nat R23Key R23Value Unit) (EffectStateRelated r23KeyEq) output (right afterLeft)}
        rightRuns (rightRespects (r211CarrierRelated origin afterLeft))) in PartialUndefined
    commuteAt left right leftRespects rightRespects origin (Just afterLeft) (Just afterRight) leftRuns rightRuns =
      rewrite rightRuns in rewrite leftRuns in bothDefined
        (replace {p = \output => PartialRelated (EffectState Nat R23Key R23Value Unit) (EffectStateRelated r23KeyEq) output (left afterRight)}
          leftRuns (leftRespects (r211CarrierRelated origin afterRight)))
        (replace {p = \output => PartialRelated (EffectState Nat R23Key R23Value Unit) (EffectStateRelated r23KeyEq) output (right afterLeft)}
          rightRuns (rightRespects (r211CarrierRelated origin afterLeft)))

0 r211CarrierIndependent :
  {before, afterState : SystemState Nat R23Key R23Value Unit Unit} ->
  {trace : Transitions before afterState} -> TraceIndependent Nat R23Key Unit Unit R23Value r23KeyEq trace
r211CarrierIndependent = MkTraceIndependent
  (\left, right, distinct, leftT, rightT => r211CarrierMapsCommute
    (runTraceEffectTransformation leftT) (runTraceEffectTransformation rightT)
    (r211CarrierTransformationRespects leftT) (r211CarrierTransformationRespects rightT))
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
      iteratorStageOutcomeRelated r23KeyEq stage moved origin (r211CarrierRelated moved origin)

public export
0 r211Bundle : ReplayInvariantBundle Nat R23Key Unit Unit R23Value r23Protocol r23NameEq r23KeyEq r211Trace
r211Bundle = MkReplayInvariantBundle aligned discipline Refl Refl Refl Refl Refl
  (r211CarrierTotal r211Trace) r211CarrierIndependent provenance protocolRanked parentRanks
  (disciplinedEndpointPrecedenceAcyclic r23Protocol r23NameEq r23KeyEq (r211State 9) reached discipline)
  (supportCombinedWellFounded r23Protocol r23NameEq (r211State 9) protocolRanked parentRanks)
  (deletionPremisesGiveSupportMatchesActive r23Protocol r23NameEq r23KeyEq (r211State 0) (r211State 9)
    r211Trace aligned discipline Refl Refl Refl Refl (r211CarrierTotal r211Trace))
  where
    0 aligned : AlignedTransitions Nat R23Key Unit Unit R23Value r23NameEq r23KeyEq r211Trace
    aligned = (AlignedStep (OInsert 1 Root r23Component) OInsertTag Refl _ (AlignedStep (OInsert 2 Root r23Component) OInsertTag Refl _ (AlignedStep (OInsert 3 Root r23Component) OInsertTag Refl _ (AlignedStep (LBegin 1) LBeginTag Refl _ (AlignedStep (LAdvance 1) LFinishTag Refl _ (AlignedStep (LBegin 2) LBeginTag Refl _ (AlignedStep (LAdvance 2) LFinishTag Refl _ (AlignedStep (LBegin 3) LBeginTag Refl _ (AlignedStep (LAdvance 3) LFinishTag Refl _ AlignedEnd)))))))))
    0 discipline : RegistrationDiscipline r23Protocol r23NameEq r211Trace
    discipline = (RegistrationDisciplineStep (r211Edge FZ) _ (Z ** Refl) (RegistrationDisciplineStep (r211Edge (FS FZ)) _ (Z ** Refl) (RegistrationDisciplineStep (r211Edge (FS (FS FZ))) _ (Z ** Refl) (RegistrationDisciplineStep (r211Edge (FS (FS (FS FZ)))) _ () (RegistrationDisciplineStep (r211Edge (FS (FS (FS (FS FZ))))) _ () (RegistrationDisciplineStep (r211Edge (FS (FS (FS (FS (FS FZ)))))) _ () (RegistrationDisciplineStep (r211Edge (FS (FS (FS (FS (FS (FS FZ))))))) _ () (RegistrationDisciplineStep (r211Edge (FS (FS (FS (FS (FS (FS (FS FZ)))))))) _ () (RegistrationDisciplineStep (r211Edge (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))) _ () RegistrationDisciplineEnd)))))))))
    0 reached : ReachedFromEmpty Nat R23Key Unit Unit R23Value r23NameEq r23KeyEq (r211State 9)
    reached = MkReachedFromEmpty (r211State 0) r211Trace aligned Refl Refl
    0 provenance : RegistrationProvenance r23Protocol r23NameEq r211Trace
    provenance = registrationDisciplineProvenance r23Protocol r23NameEq r211Trace discipline
    0 protocolRanked : RegistryProtocolRanked r23Protocol r23NameEq (r211State 9)
    protocolRanked = reachedRegistryProtocolRanked r23Protocol r23NameEq r23KeyEq reached provenance
    0 parentRanks : RegistryParentRanksIncrease r23Protocol r23NameEq (r211State 9)
    parentRanks = reachedRegistryParentRanksIncrease r23Protocol r23NameEq r23KeyEq reached provenance

public export
0 r211Unique : UniqueRawNameInsertions Nat R23Key Unit Unit R23Value r23NameEq r23KeyEq r211Trace
r211Unique = MkUniqueRawNameInsertions (\selected, parentA, parentB, componentA, componentB, a, b =>
  trans (stamp selected (locatedActionOrdinal a)
    (rawInsertionNameAtLocated Nat R23Key Unit Unit R23Value r211Trace selected parentA componentA a))
    (sym (stamp selected (locatedActionOrdinal b)
      (rawInsertionNameAtLocated Nat R23Key Unit Unit R23Value r211Trace selected parentB componentB b))))
  where
    birth : Nat -> Nat
    birth 1 = 0
    birth 2 = 1
    birth 3 = 2
    birth _ = 0
    0 stamp : (selected, ordinal : Nat) -> rawInsertionNameAt Nat R23Key Unit Unit R23Value ordinal r211Trace = Just selected -> ordinal = birth selected
    stamp selected Z exact = case exact of Refl => Refl
    stamp selected (S Z) exact = case exact of Refl => Refl
    stamp selected (S (S Z)) exact = case exact of Refl => Refl
    stamp selected (S (S (S Z))) exact = case exact of Refl impossible
    stamp selected (S (S (S (S Z)))) exact = case exact of Refl impossible
    stamp selected (S (S (S (S (S Z))))) exact = case exact of Refl impossible
    stamp selected (S (S (S (S (S (S Z)))))) exact = case exact of Refl impossible
    stamp selected (S (S (S (S (S (S (S Z))))))) exact = case exact of Refl impossible
    stamp selected (S (S (S (S (S (S (S (S Z)))))))) exact = case exact of Refl impossible
    stamp selected (S (S (S (S (S (S (S (S (S later))))))))) exact = case exact of Refl impossible

public export
0 r211Block1 : LocatedOpenEpisodeBlock Nat R23Key Unit Unit R23Value r23NameEq r23KeyEq 1 r211Trace
r211Block1 = MkLocatedOpenEpisodeBlock (r211State 3) (r211State 4) (r211State 5)
  (MoreTransitions (r211Edge FZ) (MoreTransitions (r211Edge (FS FZ)) (MoreTransitions (r211Edge (FS (FS FZ))) NoTransitions))) (MkBeginStep Refl) (MoreTransitions (r211Edge (FS (FS (FS (FS FZ))))) NoTransitions)
  (InstalledStep (LAdvance 1) LFinishTag Refl _ Refl (InstalledEnd Refl))
  (ActorWithoutForcedRoots _ (CoreLifecycleStep _ _ Refl Refl CoreLifecycleEnd)) (MoreTransitions (r211Edge (FS (FS (FS (FS (FS FZ)))))) (MoreTransitions (r211Edge (FS (FS (FS (FS (FS (FS FZ))))))) (MoreTransitions (r211Edge (FS (FS (FS (FS (FS (FS (FS FZ)))))))) (MoreTransitions (r211Edge (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))) NoTransitions))))
  (NoLifecycleByStep _ _ (\lifecycle => case lifecycle of Refl impossible) (NoLifecycleByStep _ _ (\lifecycle => case lifecycle of Refl impossible) (NoLifecycleByStep _ _ (\lifecycle => case lifecycle of Refl impossible) NoLifecycleByEnd))) (NoLifecycleByStep _ _ (\lifecycle, same => case same of Refl impossible) (NoLifecycleByStep _ _ (\lifecycle, same => case same of Refl impossible) (NoLifecycleByStep _ _ (\lifecycle, same => case same of Refl impossible) (NoLifecycleByStep _ _ (\lifecycle, same => case same of Refl impossible) NoLifecycleByEnd)))) Refl Refl

public export
0 r211Block2 : LocatedOpenEpisodeBlock Nat R23Key Unit Unit R23Value r23NameEq r23KeyEq 2 r211Trace
r211Block2 = MkLocatedOpenEpisodeBlock (r211State 5) (r211State 6) (r211State 7)
  (MoreTransitions (r211Edge FZ) (MoreTransitions (r211Edge (FS FZ)) (MoreTransitions (r211Edge (FS (FS FZ))) (MoreTransitions (r211Edge (FS (FS (FS FZ)))) (MoreTransitions (r211Edge (FS (FS (FS (FS FZ))))) NoTransitions))))) (MkBeginStep Refl) (MoreTransitions (r211Edge (FS (FS (FS (FS (FS (FS FZ))))))) NoTransitions)
  (InstalledStep (LAdvance 2) LFinishTag Refl _ Refl (InstalledEnd Refl))
  (ActorWithoutForcedRoots _ (CoreLifecycleStep _ _ Refl Refl CoreLifecycleEnd)) (MoreTransitions (r211Edge (FS (FS (FS (FS (FS (FS (FS FZ)))))))) (MoreTransitions (r211Edge (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))) NoTransitions))
  (NoLifecycleByStep _ _ (\lifecycle => case lifecycle of Refl impossible) (NoLifecycleByStep _ _ (\lifecycle => case lifecycle of Refl impossible) (NoLifecycleByStep _ _ (\lifecycle => case lifecycle of Refl impossible) (NoLifecycleByStep _ _ (\lifecycle, same => case same of Refl impossible) (NoLifecycleByStep _ _ (\lifecycle, same => case same of Refl impossible) NoLifecycleByEnd))))) (NoLifecycleByStep _ _ (\lifecycle, same => case same of Refl impossible) (NoLifecycleByStep _ _ (\lifecycle, same => case same of Refl impossible) NoLifecycleByEnd)) Refl Refl

public export
0 r211Block3 : LocatedOpenEpisodeBlock Nat R23Key Unit Unit R23Value r23NameEq r23KeyEq 3 r211Trace
r211Block3 = MkLocatedOpenEpisodeBlock (r211State 7) (r211State 8) (r211State 9)
  (MoreTransitions (r211Edge FZ) (MoreTransitions (r211Edge (FS FZ)) (MoreTransitions (r211Edge (FS (FS FZ))) (MoreTransitions (r211Edge (FS (FS (FS FZ)))) (MoreTransitions (r211Edge (FS (FS (FS (FS FZ))))) (MoreTransitions (r211Edge (FS (FS (FS (FS (FS FZ)))))) (MoreTransitions (r211Edge (FS (FS (FS (FS (FS (FS FZ))))))) NoTransitions))))))) (MkBeginStep Refl) (MoreTransitions (r211Edge (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))) NoTransitions)
  (InstalledStep (LAdvance 3) LFinishTag Refl _ Refl (InstalledEnd Refl))
  (ActorWithoutForcedRoots _ (CoreLifecycleStep _ _ Refl Refl CoreLifecycleEnd)) NoTransitions
  (NoLifecycleByStep _ _ (\lifecycle => case lifecycle of Refl impossible) (NoLifecycleByStep _ _ (\lifecycle => case lifecycle of Refl impossible) (NoLifecycleByStep _ _ (\lifecycle => case lifecycle of Refl impossible) (NoLifecycleByStep _ _ (\lifecycle, same => case same of Refl impossible) (NoLifecycleByStep _ _ (\lifecycle, same => case same of Refl impossible) (NoLifecycleByStep _ _ (\lifecycle, same => case same of Refl impossible) (NoLifecycleByStep _ _ (\lifecycle, same => case same of Refl impossible) NoLifecycleByEnd))))))) NoLifecycleByEnd Refl Refl

public export
0 r211Decomposition : ActorBlockDecomposition Nat R23Key Unit Unit R23Value r23NameEq r23KeyEq [1,2,3] r211Trace
r211Decomposition = MkActorBlockDecomposition pick ordered
  (\a, b, ain, bin, order => o19OrderedBlockRangesDisjoint r211Trace (pick a ain) (pick b bin) (ordered a b ain bin order))
  (CoveredOrchestrationStep _ _ Refl (CoveredOrchestrationStep _ _ Refl (CoveredOrchestrationStep _ _ Refl (CoveredLifecycleStep _ _ Refl (Here) (CoveredLifecycleStep _ _ Refl (Here) (CoveredLifecycleStep _ _ Refl ((There Here)) (CoveredLifecycleStep _ _ Refl ((There Here)) (CoveredLifecycleStep _ _ Refl ((There (There Here))) (CoveredLifecycleStep _ _ Refl ((There (There Here))) LifecycleActorsCoveredEnd)))))))))
  where
    0 pick : (actor : Nat) -> Elem actor [1,2,3] -> LocatedOpenEpisodeBlock Nat R23Key Unit Unit R23Value r23NameEq r23KeyEq actor r211Trace
    pick 1 member = r211Block1
    pick 2 member = r211Block2
    pick 3 member = r211Block3
    pick Z member = case member of
      Here impossible
      There more => case more of Here impossible; There later => case later of Here impossible; There absent => void (uninhabited absent)
    pick (S (S (S (S fresh)))) member = case member of
      Here impossible
      There more => case more of Here impossible; There later => case later of Here impossible; There absent => void (uninhabited absent)
    0 ordered : (a, b : Nat) -> (ain : Elem a [1,2,3]) -> (bin : Elem b [1,2,3]) -> BeforeIn a b [1,2,3] ->
      BlockBefore Nat R23Key Unit Unit R23Value r23NameEq r23KeyEq r211Trace a b (pick a ain) (pick b bin)
    ordered _ _ ain bin (BeforeHere following) = case following of
      Here => MkBlockBefore NoTransitions Refl
      There later => case later of
        Here => MkBlockBefore (MoreTransitions (r211Edge (FS (FS (FS (FS (FS FZ))))))
          (MoreTransitions (r211Edge (FS (FS (FS (FS (FS (FS FZ))))))) NoTransitions)) Refl
        There absent => void (uninhabited absent)
    ordered _ _ ain bin (BeforeThere following) = case following of
      BeforeHere later => case later of
        Here => MkBlockBefore NoTransitions Refl
        There absent => void (uninhabited absent)
      BeforeThere further => case further of
        BeforeHere absent => void (uninhabited absent)
        BeforeThere absent => case absent of BeforeHere m impossible; BeforeThere m impossible

public export
r211Swap : AdjacentActorOrderSwap Nat [1,2,3] [2,1,3]
r211Swap = MkAdjacentActorOrderSwap [] 1 2 [3] Refl Refl (\same => case same of Refl impossible)

public export
0 r211Safety : AdjacentActorSwapSafety Nat R23Key Unit Unit R23Value r23Protocol r23NameEq r23KeyEq
  r211Swap r211Trace r211Decomposition r211Bundle
r211Safety = MkAdjacentActorSwapSafety Here (There Here) (BeforeHere Here)
  (decomposedBlocksFollowOrder r211Decomposition 1 2 Here (There Here) (BeforeHere Here))
  (NoGeneratedChildStep _ _ (\parent, component, exact => case exact of Refl impossible) NoGeneratedChildEnd)
  (NoGeneratedChildStep _ _ (\parent, component, exact => case exact of Refl impossible) NoGeneratedChildEnd)
  (MkCheckedEarlyApplication _ Refl) Refl

||| Real operational consumption with a trailing untouched actor; no equality
||| with the two-name target from W22 can inhabit this fixture.
public export
0 r211Operational : OperationalAdjacentBlockSwap Nat R23Key Unit Unit R23Value r23Protocol r23NameEq r23KeyEq
  r211Swap r211Trace r211Decomposition r211Bundle r211Safety
r211Operational = snd (o19OperationalAllExpandedCores r23NameEq r23KeyEq r23Protocol r211Swap r211Trace r211Decomposition
  r211Bundle r211Safety r211Unique allCore
  (o19OneSidedNativeLabels (O19OwnedPaperLabel 1) left)
  (o19OneSidedNativeLabels (O19ExpandedRightLabel 1 2) right))
  where
    0 allCore : (actor : Nat) -> (member : Elem actor [1,2,3]) -> ActorLifecycleCore r23NameEq actor
      (blockBody (decomposedBlock r211Decomposition actor member))
    allCore 1 member = CoreLifecycleStep _ _ Refl Refl CoreLifecycleEnd
    allCore 2 member = CoreLifecycleStep _ _ Refl Refl CoreLifecycleEnd
    allCore 3 member = CoreLifecycleStep _ _ Refl Refl CoreLifecycleEnd
    allCore Z member = case member of
      Here impossible
      There more => case more of Here impossible; There later => case later of Here impossible; There absent => void (uninhabited absent)
    allCore (S (S (S (S fresh)))) member = case member of
      Here impossible
      There more => case more of Here impossible; There later => case later of Here impossible; There absent => void (uninhabited absent)
    0 left : {a, b : SystemState Nat R23Key R23Value Unit Unit} -> (step : Transition a b) ->
      OccursIn step (actorBlockTrace r211Block1) -> O19OwnedPaperLabel 1 (transitionAction step) (transitionTag step)
    left _ OccursHere = OwnedBeginLabel
    left _ (OccursLater OccursHere) = OwnedFinishLabel
    0 right : {a, b : SystemState Nat R23Key R23Value Unit Unit} -> (step : Transition a b) ->
      OccursIn step (actorBlockTrace r211Block2) -> O19ExpandedRightLabel 1 2 (transitionAction step) (transitionTag step)
    right _ OccursHere = ExpandedPaperLabel OwnedBeginLabel
    right _ (OccursLater OccursHere) = ExpandedPaperLabel OwnedFinishLabel

||| Consume the actual target selector and BOTH mixed order cases with the
||| trailing third actor. No numerical normalization of the whole TTC.
export
0 r211MixedOrderWithThird :
  (BlockBefore Nat R23Key Unit Unit R23Value r23NameEq r23KeyEq (blockSwapTrace r211Operational) 2 3
     (decomposedBlock (blockSwapBlocks r211Operational) 2 Here)
     (decomposedBlock (blockSwapBlocks r211Operational) 3 (There (There Here))),
   BlockBefore Nat R23Key Unit Unit R23Value r23NameEq r23KeyEq (blockSwapTrace r211Operational) 1 3
     (decomposedBlock (blockSwapBlocks r211Operational) 1 (There Here))
     (decomposedBlock (blockSwapBlocks r211Operational) 3 (There (There Here))))
r211MixedOrderWithThird =
  (decomposedBlocksFollowOrder (blockSwapBlocks r211Operational) 2 3 Here (There (There Here)) (BeforeHere (There Here)),
   decomposedBlocksFollowOrder (blockSwapBlocks r211Operational) 1 3 (There Here) (There (There Here)) (BeforeThere (BeforeHere Here)))

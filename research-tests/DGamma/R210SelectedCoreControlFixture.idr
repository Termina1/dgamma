module DGamma.R210SelectedCoreControlFixture

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRankObservationSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19ExpandedCartesianSpike
import DGamma.CP5O19WholeBlockSpike
import DGamma.CP5O19ExpandedWholeSpike
import DGamma.CP5O19ExpandedCoreReachSpike
import DGamma.CP5O19PhysicalOriginSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19CartesianColumnsSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5O19ReachedDecompositionSpike
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.CP4Support
import DGamma.CP4SupportSolution
import DGamma.CP4RecoveryEffectRespect
import DGamma.CP4DeletionSelectedForeignLifecycleAnchorEndpoint
import DGamma.R39RelationalMapAlgebraPositive
import DGamma.Unified
import DGamma.R210EmptyControlReplayPositive
import Data.List
import Data.List.Elem
import Data.Fin
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| New native two-episode schedule, not the R45/R209 child fixture path.
||| Roots 4 and 5 are installed in full; child 6 is born, retired and removed
||| during root 5's OWN checked body, before the final pure yielding step.
public export
r210CoreState : Nat -> SystemState Nat R45Key R45Value Unit String
r210CoreState position = MkSystemState () (cut position)
  where
    root4 : Registry Nat R45Key R45Value Unit String
    root4 = insertBinding @{r45NameEq} 4 r45ChildFreshRoot emptyContext Refl
      where
        r45ChildFreshRoot : Fiber Nat R45Key R45Value Unit String
        r45ChildFreshRoot = freshFiber r45Child Root
    roots : Registry Nat R45Key R45Value Unit String
    roots = insertBinding @{r45NameEq} 5 r45ParentFresh root4 Refl
    opening4 : Registry Nat R45Key R45Value Unit String
    opening4 = replaceBinding @{r45NameEq} 4 (MkFiber r45Child Root False emptyOwned (Reloading [] id EmptyView)) roots
    finished4 : Registry Nat R45Key R45Value Unit String
    finished4 = replaceBinding @{r45NameEq} 4 (MkFiber r45Child Root False emptyOwned (Active id EmptyView)) opening4
    opening5 : Registry Nat R45Key R45Value Unit String
    opening5 = replaceBinding @{r45NameEq} 5 r45ParentBegun finished4
    child6 : Registry Nat R45Key R45Value Unit String
    child6 = insertBinding @{r45NameEq} 6 (freshFiber r45Child (ChildOf 5)) opening5 Refl
    retired6 : Registry Nat R45Key R45Value Unit String
    retired6 = replaceBinding @{r45NameEq} 6 (retireFiber (freshFiber r45Child (ChildOf 5))) child6
    removed6 : Registry Nat R45Key R45Value Unit String
    removed6 = deleteBinding @{r45NameEq} 6 retired6
    cut : Nat -> Registry Nat R45Key R45Value Unit String
    cut 0 = emptyContext
    cut 1 = root4
    cut 2 = roots
    cut 3 = opening4
    cut 4 = finished4
    cut 5 = opening5
    cut 6 = child6
    cut 7 = retired6
    cut _ = removed6

public export
0 r210CoreEdge : (position : Fin 8) -> Transition (r210CoreState (finToNat position)) (r210CoreState (S (finToNat position)))
r210CoreEdge FZ = Fired r45NameEq r45KeyEq (OInsert 4 Root r45Child) OInsertTag Refl
r210CoreEdge (FS FZ) = Fired r45NameEq r45KeyEq (OInsert 5 Root r45Parent) OInsertTag Refl
r210CoreEdge (FS (FS FZ)) = Fired r45NameEq r45KeyEq (LBegin 4) LBeginTag Refl
r210CoreEdge (FS (FS (FS FZ))) = Fired r45NameEq r45KeyEq (LAdvance 4) LFinishTag Refl
r210CoreEdge (FS (FS (FS (FS FZ)))) = Fired r45NameEq r45KeyEq (LBegin 5) LBeginTag Refl
r210CoreEdge (FS (FS (FS (FS (FS FZ))))) = Fired r45NameEq r45KeyEq (OInsert 6 (ChildOf 5) r45Child) OInsertTag Refl
r210CoreEdge (FS (FS (FS (FS (FS (FS FZ)))))) = Fired r45NameEq r45KeyEq (ORetire 6) ORetireTag Refl
r210CoreEdge (FS (FS (FS (FS (FS (FS (FS FZ))))))) = Fired r45NameEq r45KeyEq (ORemove 6) ORemoveTag Refl

||| Observe the actual fully reduced checked Finish. Its destination is
||| selected by the native evaluator, not equated to a guessed table proof.
public export
0 r210CoreFinish : (end : SystemState Nat R45Key R45Value Unit String **
  checkedApplyAction @{r45NameEq} @{r45KeyEq} (LAdvance 5) (r210CoreState 8) = Just (LFinishTag, end))
r210CoreFinish = (_ ** Refl)

public export
0 r210CoreTrace : Transitions (r210CoreState 0) (DPair.fst r210CoreFinish)
r210CoreTrace =
  (MoreTransitions (r210CoreEdge FZ)
    (MoreTransitions (r210CoreEdge (FS FZ))
      (MoreTransitions (r210CoreEdge (FS (FS FZ)))
        (MoreTransitions (r210CoreEdge (FS (FS (FS FZ))))
          (MoreTransitions (r210CoreEdge (FS (FS (FS (FS FZ)))))
            (MoreTransitions (r210CoreEdge (FS (FS (FS (FS (FS FZ))))))
              (MoreTransitions (r210CoreEdge (FS (FS (FS (FS (FS (FS FZ)))))))
                (MoreTransitions (r210CoreEdge (FS (FS (FS (FS (FS (FS (FS FZ))))))))
                  (MoreTransitions (Fired r45NameEq r45KeyEq (LAdvance 5) LFinishTag (DPair.snd r210CoreFinish)) NoTransitions)))))))))

public export
0 r210RightCore : Transitions (r210CoreState 5) (DPair.fst r210CoreFinish)
r210RightCore =
  (MoreTransitions (r210CoreEdge (FS (FS (FS (FS (FS FZ))))))
    (MoreTransitions (r210CoreEdge (FS (FS (FS (FS (FS (FS FZ)))))))
      (MoreTransitions (r210CoreEdge (FS (FS (FS (FS (FS (FS (FS FZ))))))))
        (MoreTransitions (Fired r45NameEq r45KeyEq (LAdvance 5) LFinishTag (DPair.snd r210CoreFinish)) NoTransitions))))

public export
0 r210FixtureLeft : LocatedOpenEpisodeBlock Nat R45Key Unit String R45Value r45NameEq r45KeyEq 4 r210CoreTrace
r210FixtureLeft = MkLocatedOpenEpisodeBlock (r210CoreState 2) (r210CoreState 3) (r210CoreState 4)
  (MoreTransitions (r210CoreEdge FZ) (MoreTransitions (r210CoreEdge (FS FZ)) NoTransitions))
  (MkBeginStep Refl) (MoreTransitions (r210CoreEdge (FS (FS (FS FZ)))) NoTransitions)
  (InstalledStep (LAdvance 4) LFinishTag Refl _ Refl (InstalledEnd Refl))
  (ActorWithoutForcedRoots _ (CoreLifecycleStep _ _ Refl Refl CoreLifecycleEnd))
  (MoreTransitions (r210CoreEdge (FS (FS (FS (FS FZ))))) r210RightCore)
  (NoLifecycleByStep _ _ (\active => case active of Refl impossible) (NoLifecycleByStep _ _ (\active => case active of Refl impossible) NoLifecycleByEnd))
  (NoLifecycleByStep _ _ (\active, same => case same of Refl impossible)
    (NoLifecycleByStep _ _ (\active => case active of Refl impossible)
      (NoLifecycleByStep _ _ (\active => case active of Refl impossible)
        (NoLifecycleByStep _ _ (\active => case active of Refl impossible)
          (NoLifecycleByStep _ _ (\active, same => case same of Refl impossible) NoLifecycleByEnd))))) Refl Refl

public export
0 r210FixtureRight : LocatedOpenEpisodeBlock Nat R45Key Unit String R45Value r45NameEq r45KeyEq 5 r210CoreTrace
r210FixtureRight = MkLocatedOpenEpisodeBlock (r210CoreState 4) (r210CoreState 5) (DPair.fst r210CoreFinish)
  (MoreTransitions (r210CoreEdge FZ) (MoreTransitions (r210CoreEdge (FS FZ))
    (MoreTransitions (r210CoreEdge (FS (FS FZ))) (MoreTransitions (r210CoreEdge (FS (FS (FS FZ)))) NoTransitions))))
  (MkBeginStep Refl) r210RightCore
  (InstalledStep (OInsert 6 (ChildOf 5) r45Child) OInsertTag Refl _ Refl
    (InstalledStep (ORetire 6) ORetireTag Refl _ Refl
      (InstalledStep (ORemove 6) ORemoveTag Refl _ Refl
        (InstalledStep (LAdvance 5) LFinishTag (DPair.snd r210CoreFinish) _ Refl (InstalledEnd Refl)))))
  (ActorWithoutForcedRoots r210RightCore
    (CoreYieldedRegistrationStep _ _ Refl
      (CoreChildRetireStep _ _ 6 (freshFiber r45Child (ChildOf 5)) Refl Refl Refl
        (CoreChildRemoveStep _ _ 6 (retireFiber (freshFiber r45Child (ChildOf 5))) Refl Refl Refl
          (CoreLifecycleStep _ _ Refl Refl CoreLifecycleEnd)))))
  NoTransitions
  (NoLifecycleByStep _ _ (\active => case active of Refl impossible)
    (NoLifecycleByStep _ _ (\active => case active of Refl impossible)
      (NoLifecycleByStep _ _ (\active, same => case same of Refl impossible)
        (NoLifecycleByStep _ _ (\active, same => case same of Refl impossible) NoLifecycleByEnd))))
  NoLifecycleByEnd Refl Refl

public export
0 r210FixtureDecomposition : ActorBlockDecomposition Nat R45Key Unit String R45Value r45NameEq r45KeyEq [4,5] r210CoreTrace
r210FixtureDecomposition = MkActorBlockDecomposition pick ordered
  (\a, b, ain, bin, order => o19OrderedBlockRangesDisjoint r210CoreTrace (pick a ain) (pick b bin) (ordered a b ain bin order))
  (CoveredOrchestrationStep _ _ Refl (CoveredOrchestrationStep _ _ Refl
    (CoveredLifecycleStep _ _ Refl Here (CoveredLifecycleStep _ _ Refl Here
      (CoveredLifecycleStep _ _ Refl (There Here) (CoveredOrchestrationStep _ _ Refl
        (CoveredOrchestrationStep _ _ Refl (CoveredOrchestrationStep _ _ Refl
          (CoveredLifecycleStep _ _ Refl (There Here) LifecycleActorsCoveredEnd)))))))))
  where
    0 pick : (actor : Nat) -> Elem actor [4,5] -> LocatedOpenEpisodeBlock Nat R45Key Unit String R45Value r45NameEq r45KeyEq actor r210CoreTrace
    pick 4 member = r210FixtureLeft
    pick 5 member = r210FixtureRight
    pick Z member = case member of
      Here impossible
      There later => case later of Here impossible; There absent => void (uninhabited absent)
    pick (S Z) member = case member of
      Here impossible
      There later => case later of Here impossible; There absent => void (uninhabited absent)
    pick (S (S Z)) member = case member of
      Here impossible
      There later => case later of Here impossible; There absent => void (uninhabited absent)
    pick (S (S (S Z))) member = case member of
      Here impossible
      There later => case later of Here impossible; There absent => void (uninhabited absent)
    pick (S (S (S (S (S (S another)))))) member = case member of
      Here impossible
      There later => case later of Here impossible; There absent => void (uninhabited absent)
    0 ordered : (a, b : Nat) -> (ain : Elem a [4,5]) -> (bin : Elem b [4,5]) -> BeforeIn a b [4,5] ->
      BlockBefore Nat R45Key Unit String R45Value r45NameEq r45KeyEq r210CoreTrace a b (pick a ain) (pick b bin)
    ordered _ _ ain bin (BeforeHere following) = case following of
      Here => MkBlockBefore NoTransitions Refl
      There absent => void (uninhabited absent)
    ordered _ _ ain bin (BeforeThere following) = case following of
      BeforeHere absent => void (uninhabited absent)
      BeforeThere absent => case absent of BeforeHere m impossible; BeforeThere m impossible

0 r210CoreStructural :
  (AlignedTransitions Nat R45Key Unit String R45Value r45NameEq r45KeyEq r210CoreTrace,
   RegistrationDiscipline r45Protocol r45NameEq r210CoreTrace,
   TraceComponentsTotal r45NameEq r45KeyEq r210CoreTrace)
r210CoreStructural =
  ((AlignedStep (OInsert 4 Root r45Child) OInsertTag Refl _
    (AlignedStep (OInsert 5 Root r45Parent) OInsertTag Refl _
    (AlignedStep (LBegin 4) LBeginTag Refl _
    (AlignedStep (LAdvance 4) LFinishTag Refl _
    (AlignedStep (LBegin 5) LBeginTag Refl _
    (AlignedStep (OInsert 6 (ChildOf 5) r45Child) OInsertTag Refl _
    (AlignedStep (ORetire 6) ORetireTag Refl _
    (AlignedStep (ORemove 6) ORemoveTag Refl _
    (AlignedStep (LAdvance 5) LFinishTag (DPair.snd r210CoreFinish) _
      AlignedEnd))))))))),
  (RegistrationDisciplineStep (r210CoreEdge FZ) _ (1 ** Refl)
    (RegistrationDisciplineStep (r210CoreEdge (FS FZ)) _ (0 ** Refl)
    (RegistrationDisciplineStep (r210CoreEdge (FS (FS FZ))) _ ()
    (RegistrationDisciplineStep (r210CoreEdge (FS (FS (FS FZ)))) _ ()
    (RegistrationDisciplineStep (r210CoreEdge (FS (FS (FS (FS FZ))))) _ ()
    (RegistrationDisciplineStep (r210CoreEdge (FS (FS (FS (FS (FS FZ)))))) _ (MkParentRegistrationYield r45ParentBegun Refl r45YieldingStep [] id EmptyView Refl Here 0 1 Refl Refl 0 Refl Refl,
        ChildRetiredBeforeParent (ChildRetiresNow (r210CoreEdge (FS (FS (FS (FS (FS (FS FZ))))))) _ Refl))
    (RegistrationDisciplineStep (r210CoreEdge (FS (FS (FS (FS (FS (FS FZ))))))) _ ()
    (RegistrationDisciplineStep (r210CoreEdge (FS (FS (FS (FS (FS (FS (FS FZ)))))))) _ ()
    (RegistrationDisciplineStep (Fired r45NameEq r45KeyEq (LAdvance 5) LFinishTag (DPair.snd r210CoreFinish)) _ ()
      RegistrationDisciplineEnd))))))))),
  totalOnR45 r210CoreTrace)
  where
    0 totalOnR45 : {start, end : SystemState Nat R45Key R45Value Unit String} ->
      (trace : Transitions start end) -> TraceComponentsTotal r45NameEq r45KeyEq trace
    totalOnR45 NoTransitions = TraceComponentsTotalEnd
    totalOnR45 (MoreTransitions step rest) = TraceComponentsTotalStep step rest
      (\fiber, found, active, key, member => case key of _ impossible) (totalOnR45 rest)

0 r210CoreIndependent :
  {before, afterState : SystemState Nat R45Key R45Value Unit String} ->
  {trace : Transitions before afterState} -> TraceIndependent Nat R45Key Unit String R45Value r45KeyEq trace
r210CoreIndependent = MkTraceIndependent
  (\left, right, distinct, leftT, rightT => r210CoreMapsCommute
    (runTraceEffectTransformation leftT) (runTraceEffectTransformation rightT)
    (r210CoreTransformationRespects leftT) (r210CoreTransformationRespects rightT))
  (\left, right, distinct, stage, foreign, origin => stable stage
    (runTraceEffectTransformation foreign) origin (runTraceEffectTransformation foreign origin) Refl)
  where
    0 r210CoreRelated : (left, right : EffectState Nat R45Key R45Value Unit) ->
      EffectStateRelated r45KeyEq left right
    r210CoreRelated (MkEffectState () leftTables) (MkEffectState () rightTables) =
      MkEffectStateRelated Refl (\selected => trans (empty (leftTables selected)) (sym (empty (rightTables selected))))
      where
        0 empty : (table : CoeffectContext R45Key R45Value) -> bindings table = []
        empty (MkCoeffectContext [] _) = Refl
        empty (MkCoeffectContext (Bind key _ :: _) _) = case key of _ impossible

    0 r210CoreTransformationRespects :
      {before, afterState : SystemState Nat R45Key R45Value Unit String} ->
      {trace : Transitions before afterState} -> {actor : Nat} ->
      (transformation : TraceEffectTransformation Nat R45Key Unit String R45Value actor trace) ->
      PartialMapsRelated (EffectStateEquivalence r45KeyEq)
        (runTraceEffectTransformation transformation) (runTraceEffectTransformation transformation)
    r210CoreTransformationRespects TraceIdentity related = PartialDefined related
    r210CoreTransformationRespects (TraceGenerator generator) related =
      replayTraceGeneratorMapRespects r45KeyEq generator related
    r210CoreTransformationRespects (TraceCompose after before) {x} {y} related =
      r39PartialMapsRelatedCompose {keyEq = r45KeyEq}
        (r210CoreTransformationRespects after) (r210CoreTransformationRespects before) related

    0 r210CoreMapsCommute :
      (left, right : PartialMap (EffectState Nat R45Key R45Value Unit)) ->
      PartialMapsRelated (EffectStateEquivalence r45KeyEq) left left ->
      PartialMapsRelated (EffectStateEquivalence r45KeyEq) right right ->
      PartialCommute (EffectStateEquivalence r45KeyEq) left right
    r210CoreMapsCommute left right leftRespects rightRespects origin =
      commuteAt left right leftRespects rightRespects origin (left origin) (right origin) Refl Refl

      where
        0 undefinedRight :
          {result : Maybe (EffectState Nat R45Key R45Value Unit)} ->
          PartialRelated (EffectState Nat R45Key R45Value Unit) (EffectStateRelated r45KeyEq) Nothing result ->
          result = Nothing
        undefinedRight PartialUndefined = Refl

        0 bothDefined :
          {first, second : EffectState Nat R45Key R45Value Unit} ->
          {leftResult, rightResult : Maybe (EffectState Nat R45Key R45Value Unit)} ->
          PartialRelated (EffectState Nat R45Key R45Value Unit) (EffectStateRelated r45KeyEq) (Just first) leftResult ->
          PartialRelated (EffectState Nat R45Key R45Value Unit) (EffectStateRelated r45KeyEq) (Just second) rightResult ->
          PartialRelated (EffectState Nat R45Key R45Value Unit) (EffectStateRelated r45KeyEq) leftResult rightResult
        bothDefined (PartialDefined firstRelated) (PartialDefined secondRelated) =
          PartialDefined (r210CoreRelated _ _)

        0 commuteAt :
          (left, right : PartialMap (EffectState Nat R45Key R45Value Unit)) ->
          PartialMapsRelated (EffectStateEquivalence r45KeyEq) left left ->
          PartialMapsRelated (EffectStateEquivalence r45KeyEq) right right ->
          (origin : EffectState Nat R45Key R45Value Unit) ->
          (leftResult, rightResult : Maybe (EffectState Nat R45Key R45Value Unit)) ->
          left origin = leftResult -> right origin = rightResult ->
          PartialRelated (EffectState Nat R45Key R45Value Unit) (EffectStateRelated r45KeyEq)
            (partialCompose left right origin) (partialCompose right left origin)
        commuteAt left right leftRespects rightRespects origin Nothing Nothing leftRuns rightRuns =
          rewrite rightRuns in rewrite leftRuns in PartialUndefined
        commuteAt left right leftRespects rightRespects origin Nothing (Just afterRight) leftRuns rightRuns =
          rewrite rightRuns in rewrite leftRuns in
          rewrite undefinedRight (replace
            {p = \output => PartialRelated (EffectState Nat R45Key R45Value Unit) (EffectStateRelated r45KeyEq) output (left afterRight)}
            leftRuns (leftRespects (r210CoreRelated origin afterRight))) in PartialUndefined
        commuteAt left right leftRespects rightRespects origin (Just afterLeft) Nothing leftRuns rightRuns =
          rewrite rightRuns in rewrite leftRuns in
          rewrite undefinedRight (replace
            {p = \output => PartialRelated (EffectState Nat R45Key R45Value Unit) (EffectStateRelated r45KeyEq) output (right afterLeft)}
            rightRuns (rightRespects (r210CoreRelated origin afterLeft))) in PartialUndefined
        commuteAt left right leftRespects rightRespects origin (Just afterLeft) (Just afterRight) leftRuns rightRuns =
          rewrite rightRuns in rewrite leftRuns in bothDefined
            (replace {p = \output => PartialRelated (EffectState Nat R45Key R45Value Unit) (EffectStateRelated r45KeyEq) output (left afterRight)}
              leftRuns (leftRespects (r210CoreRelated origin afterRight)))
            (replace {p = \output => PartialRelated (EffectState Nat R45Key R45Value Unit) (EffectStateRelated r45KeyEq) output (right afterLeft)}
              rightRuns (rightRespects (r210CoreRelated origin afterLeft)))

    0 stable : {actor : Nat} ->
      (stage : IteratorStage Nat R45Key Unit String R45Value actor trace) ->
      (foreign : PartialMap (EffectState Nat R45Key R45Value Unit)) ->
      (origin : EffectState Nat R45Key R45Value Unit) ->
      (observed : Maybe (EffectState Nat R45Key R45Value Unit)) ->
      foreign origin = observed -> IteratorOutcomeStableUnder r45KeyEq stage foreign origin
    stable stage foreign origin Nothing exact = rewrite exact in ()
    stable stage foreign origin (Just moved) exact = rewrite exact in
      iteratorStageOutcomeRelated r45KeyEq stage moved origin (r210CoreRelated moved origin)

public export
0 r210CoreBundle : ReplayInvariantBundle Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq r210CoreTrace
r210CoreBundle = MkReplayInvariantBundle (fst r210CoreStructural) (fst (snd r210CoreStructural)) Refl Refl Refl Refl Refl
  (snd (snd r210CoreStructural)) r210CoreIndependent provenance protocolRanked parentRanks
  (disciplinedEndpointPrecedenceAcyclic r45Protocol r45NameEq r45KeyEq (DPair.fst r210CoreFinish) reached (fst (snd r210CoreStructural)))
  (supportCombinedWellFounded r45Protocol r45NameEq (DPair.fst r210CoreFinish) protocolRanked parentRanks)
  (deletionPremisesGiveSupportMatchesActive r45Protocol r45NameEq r45KeyEq (r210CoreState 0) (DPair.fst r210CoreFinish)
    r210CoreTrace (fst r210CoreStructural) (fst (snd r210CoreStructural)) Refl Refl Refl Refl (snd (snd r210CoreStructural)))
  where
    0 reached : ReachedFromEmpty Nat R45Key Unit String R45Value r45NameEq r45KeyEq (DPair.fst r210CoreFinish)
    reached = MkReachedFromEmpty (r210CoreState 0) r210CoreTrace (fst r210CoreStructural) Refl Refl
    0 provenance : RegistrationProvenance r45Protocol r45NameEq r210CoreTrace
    provenance = registrationDisciplineProvenance r45Protocol r45NameEq r210CoreTrace (fst (snd r210CoreStructural))
    0 protocolRanked : RegistryProtocolRanked r45Protocol r45NameEq (DPair.fst r210CoreFinish)
    protocolRanked = reachedRegistryProtocolRanked r45Protocol r45NameEq r45KeyEq reached provenance
    0 parentRanks : RegistryParentRanksIncrease r45Protocol r45NameEq (DPair.fst r210CoreFinish)
    parentRanks = reachedRegistryParentRanksIncrease r45Protocol r45NameEq r45KeyEq reached provenance

public export
0 r210CoreUnique : UniqueRawNameInsertions Nat R45Key Unit String R45Value r45NameEq r45KeyEq r210CoreTrace
r210CoreUnique = MkUniqueRawNameInsertions (\selected, parentA, parentB, componentA, componentB, a, b =>
  trans (stamp selected (locatedActionOrdinal a)
    (rawInsertionNameAtLocated Nat R45Key Unit String R45Value r210CoreTrace selected parentA componentA a))
    (sym (stamp selected (locatedActionOrdinal b)
      (rawInsertionNameAtLocated Nat R45Key Unit String R45Value r210CoreTrace selected parentB componentB b))))
  where
    birth : Nat -> Nat
    birth 4 = 0
    birth 5 = 1
    birth 6 = 5
    birth _ = 0
    0 stamp : (selected, ordinal : Nat) -> rawInsertionNameAt Nat R45Key Unit String R45Value ordinal r210CoreTrace = Just selected -> ordinal = birth selected
    stamp selected Z exact = case exact of Refl => Refl
    stamp selected ((S Z)) exact = case exact of Refl => Refl
    stamp selected ((S (S Z))) exact = case exact of Refl impossible
    stamp selected ((S (S (S Z)))) exact = case exact of Refl impossible
    stamp selected ((S (S (S (S Z))))) exact = case exact of Refl impossible
    stamp selected ((S (S (S (S (S Z)))))) exact = case exact of Refl => Refl
    stamp selected ((S (S (S (S (S (S Z))))))) exact = case exact of Refl impossible
    stamp selected ((S (S (S (S (S (S (S Z)))))))) exact = case exact of Refl impossible
    stamp selected ((S (S (S (S (S (S (S (S Z))))))))) exact = case exact of Refl impossible
    stamp selected (S (S (S (S (S (S (S (S (S later))))))))) exact = case exact of Refl impossible

public export
r210CoreSwap : AdjacentActorOrderSwap Nat [4,5] [5,4]
r210CoreSwap = MkAdjacentActorOrderSwap [] 4 5 [] Refl Refl (\same => case same of Refl impossible)

public export
0 r210CoreSafety : AdjacentActorSwapSafety Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq
  r210CoreSwap r210CoreTrace r210FixtureDecomposition r210CoreBundle
r210CoreSafety = MkAdjacentActorSwapSafety Here (There Here) (BeforeHere Here)
  (decomposedBlocksFollowOrder r210FixtureDecomposition 4 5 Here (There Here) (BeforeHere Here))
  (NoGeneratedChildStep _ _ (\parent, component, exact => case exact of Refl impossible) NoGeneratedChildEnd)
  (NoGeneratedChildStep _ _ (\parent, component, exact => case exact of Refl impossible)
    (NoGeneratedChildStep _ _ (\parent, component, exact => case exact of Refl impossible)
      (NoGeneratedChildStep _ _ (\parent, component, exact => case exact of Refl impossible)
        (NoGeneratedChildStep _ _ (\parent, component, exact => case exact of Refl impossible) NoGeneratedChildEnd))))
  (MkCheckedEarlyApplication _ Refl) Refl

0 r210FixtureClasses :
  (O19LocalLabels (O19OwnedPaperLabel 4) (actorBlockTrace r210FixtureLeft),
   O19LocalLabels (O19ExpandedRightLabel 4 5) (actorBlockTrace r210FixtureRight))
r210FixtureClasses =
  (extend (O19OwnedPaperLabel 4) (beginTransition (blockOpening r210FixtureLeft)) _ OwnedBeginLabel
    (extend (O19OwnedPaperLabel 4) (r210CoreEdge (FS (FS (FS FZ)))) NoTransitions OwnedFinishLabel (emptyLabels {label = O19OwnedPaperLabel 4})),
   extend (O19ExpandedRightLabel 4 5) (beginTransition (blockOpening r210FixtureRight)) _ (ExpandedPaperLabel OwnedBeginLabel)
    (extend (O19ExpandedRightLabel 4 5) (r210CoreEdge (FS (FS (FS (FS (FS FZ)))))) _
      (ExpandedChildLabel 6 r45Child (\same => case same of Refl impossible))
      (extend (O19ExpandedRightLabel 4 5) (r210CoreEdge (FS (FS (FS (FS (FS (FS FZ))))))) _
        (ExpandedControlLabel 6 LocalRetire (\same => case same of Refl impossible))
        (extend (O19ExpandedRightLabel 4 5) (r210CoreEdge (FS (FS (FS (FS (FS (FS (FS FZ)))))))) _
          (ExpandedControlLabel 6 LocalRemove (\same => case same of Refl impossible))
          (extend (O19ExpandedRightLabel 4 5) (Fired r45NameEq r45KeyEq (LAdvance 5) LFinishTag (DPair.snd r210CoreFinish))
            NoTransitions (ExpandedPaperLabel OwnedFinishLabel) (emptyLabels {label = O19ExpandedRightLabel 4 5}))))))
  where
    0 nowhere : {state, before, afterState : SystemState Nat R45Key R45Value Unit String} ->
      {step : Transition before afterState} -> OccursIn step (NoTransitions {state}) -> Void
    nowhere OccursHere impossible
    nowhere (OccursLater _) impossible
    0 emptyLabels : {label : Action Nat R45Key R45Value Unit String -> RuleTag -> Type} ->
      {state : SystemState Nat R45Key R45Value Unit String} -> O19LocalLabels label (NoTransitions {state})
    emptyLabels occurrence = void (nowhere (o19LocatedMember occurrence))
    0 extend : (label : Action Nat R45Key R45Value Unit String -> RuleTag -> Type) ->
      {before, middle, end : SystemState Nat R45Key R45Value Unit String} ->
      (head : Transition before middle) -> (tail : Transitions middle end) ->
      label (transitionAction head) (transitionTag head) -> O19LocalLabels label tail ->
      O19LocalLabels label (MoreTransitions head tail)
    extend label head tail headLabel tailLabels occurrence =
      replace {p = \action => label action (transitionTag (locatedTransition occurrence))}
        (locatedAction occurrence) (memberLabel (locatedTransition occurrence) (o19LocatedMember occurrence))
      where
        0 memberLabel : {a, b : SystemState Nat R45Key R45Value Unit String} ->
          (step : Transition a b) -> OccursIn step (MoreTransitions head tail) -> label (transitionAction step) (transitionTag step)
        memberLabel _ OccursHere = headLabel
        memberLabel step (OccursLater occurs) = case o19LocatedNativeTag tail step occurs of
          (atTail ** tag) => replace {p = label (transitionAction step)} tag (tailLabels atTail)

||| A concrete 2 by 5 expanded grid. Both complete selected episodes and the
||| original child birth + Retire + Remove are crossed on ONE sealed history.
public export
0 r210FixtureWhole : O19WholeBlockUnconditionalObligation Nat R45Key Unit String R45Value
  r45NameEq r45KeyEq r45Protocol r210CoreSwap r210CoreTrace r210FixtureDecomposition r210CoreBundle r210CoreSafety r210CoreUnique
r210FixtureWhole = o19WholeFromExpandedSelectedColumns r45NameEq r45KeyEq r45Protocol
  r210CoreSwap r210CoreTrace r210FixtureDecomposition r210CoreBundle r210CoreSafety r210CoreUnique
  (o19ExpandedSelectedColumns r45NameEq r45KeyEq r45Protocol r210CoreSwap r210CoreTrace r210FixtureDecomposition r210CoreBundle
    r210CoreSafety r210CoreUnique (fst r210FixtureClasses) (snd r210FixtureClasses))

||| First complete nonlegacy fixture: real 2x5 episodes, exact reached
||| core including child lookups, and actual operational consumption.
public export
0 r210FixtureOperational : OperationalAdjacentBlockSwap Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq
  r210CoreSwap r210CoreTrace r210FixtureDecomposition r210CoreBundle r210CoreSafety
r210FixtureOperational = snd (o19OperationalTwoExpandedCores r45NameEq r45KeyEq r45Protocol
  r210CoreSwap r210CoreTrace r210FixtureDecomposition r210CoreBundle r210CoreSafety r210CoreUnique Refl
  (CoreLifecycleStep _ _ Refl Refl CoreLifecycleEnd)
  (CoreYieldedRegistrationStep _ _ Refl
    (CoreChildRetireStep _ _ 6 (freshFiber r45Child (ChildOf 5)) Refl Refl Refl
      (CoreChildRemoveStep _ _ 6 (retireFiber (freshFiber r45Child (ChildOf 5))) Refl Refl Refl
        (CoreLifecycleStep _ _ Refl Refl CoreLifecycleEnd))))
  (fst r210FixtureClasses) (snd r210FixtureClasses))

||| The number and complete reached right/residual words are projections
||| from the one measured column run (not evaluation of a second trace).
export
0 r210FixtureWholeMeasurements :
  (finiteAdjacentSwapNodeCount (cursorDerivation (columnCursor (expandedRun r210FixtureWhole))) = 10,
   o19ActionWord (columnRight (expandedRun r210FixtureWhole)) =
     [LBegin 5, OInsert 6 (ChildOf 5) r45Child, ORetire 6, ORemove 6, LAdvance 5],
   o19ActionWord (columnRest (expandedRun r210FixtureWhole)) = [LBegin 4, LAdvance 4])
r210FixtureWholeMeasurements =
  (o19ActualFiniteProductCountObligation r210FixtureWhole,
   columnRightWord (expandedRun r210FixtureWhole), columnRestWord (expandedRun r210FixtureWhole))

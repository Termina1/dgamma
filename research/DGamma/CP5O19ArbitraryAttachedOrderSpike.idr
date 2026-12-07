module DGamma.CP5O19ArbitraryAttachedOrderSpike

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRankObservationSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19PhysicalOriginSpike
import DGamma.CP5O19CartesianSitePlanSpike
import DGamma.CP5O19OrdinalPlanSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19CartesianColumnsSpike
import DGamma.CP5O19CartesianLengthSpike
import DGamma.CP5O19CartesianNumericSpike
import DGamma.CP5O19ExpandedCartesianSpike
import DGamma.CP5O19ActualCartesianSpike
import DGamma.CP5O19ExpandedWholeSpike
import DGamma.CP5O19ExpandedCoreReachSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5O19ExpandedControlRowSpike
import DGamma.CP5O19OneSidedColumnsSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5O19ReachedBlocksSpike
import DGamma.CP5O19WholeBlockSpike
import DGamma.CP5O19ExpandedAssemblySpike
import DGamma.CP5O19RootInputSeparationSpike
import DGamma.CP5O19ReachedDecompositionSpike
import DGamma.CP5O19SameChainAssemblySpike
import DGamma.CP5O19PaperBranchCompletenessSpike
import DGamma.CP5O19SanctionedOpeningGuardSpike
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality
import DGamma.CP5O19GridCertificationSpike
import DGamma.CP5O19AttachedReachSpike
import DGamma.CP5O19OneSidedRootRowSpike
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.CP5O19CartesianWordRowSpike
import DGamma.CP5O19CartesianInsertionSpike
import DGamma.CP5O19AdjacentReplayProducerSpike
import DGamma.CP5O19MixedRowDispatcherSpike
import DGamma.CP5O19PairObservationSpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import Data.Maybe
import DGamma.CP5O19UntouchedCoreSpike

%default total
%unbound_implicits off

||| Seal the actual column run and expose its equation at construction.
export
0 o19ObservedColumnsWholeAndRun :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {first, sourceLast : SystemState name key value world error} -> (source : Transitions first sourceLast) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks bundle) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (result : O19ExpandedColumns name key world error value protocol nameEq keyEq source
    (traceBeforeBlock (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)))
    (o19ActionWord (actorBlockTrace (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))))
    (o19ActionWord (actorBlockTrace (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))))
    (o19ActionWord (traceAfterBlock (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))))) ->
  (whole : O19WholeBlockUnconditionalObligation name key world error value nameEq keyEq protocol swap source blocks bundle safety unique **
    expandedRun whole = expandedColumns result)
o19ObservedColumnsWholeAndRun nameEq keyEq protocol swap source blocks bundle safety unique result =
  (MkO19WholeBlockUnconditionalObligation (expandedColumns result) count nonempty
    (o19WholeFromObservedChain nameEq keyEq protocol swap source blocks bundle safety
      (cursorTrace (columnCursor (expandedColumns result))) (cursorDerivation (columnCursor (expandedColumns result))) nonempty count localPlan) ** Refl)
  where
    0 leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorLeft swap) source
    leftBlock = decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)
    0 rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorRight swap) source
    rightBlock = decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)
    0 count : finiteAdjacentSwapNodeCount (cursorDerivation (columnCursor (expandedColumns result))) =
      actorBlockTransitionCount leftBlock * actorBlockTransitionCount rightBlock
    count = trans (columnNodeCount (expandedColumns result))
      (cong2 (*) (o19ActionWordLength (actorBlockTrace leftBlock)) (o19ActionWordLength (actorBlockTrace rightBlock)))
    0 nonempty : O19NonEmptyChain name key world error value protocol nameEq keyEq (cursorDerivation (columnCursor (expandedColumns result)))
    nonempty = o19ObserveNonEmptyChain (cursorDerivation (columnCursor (expandedColumns result))) (\zero => uninhabited (trans (sym count) zero))
    0 localPlan : BlockCrossingOriginPlan name key world error value protocol nameEq keyEq source leftBlock rightBlock
      (identityActionRegistrationReplayCorrespondence source) (cursorDerivation (columnCursor (expandedColumns result)))
      (o19GridPairs Z Z (actorBlockTransitionCount leftBlock) (actorBlockTransitionCount rightBlock))
    localPlan = o19LocalizeGlobalPlan leftBlock rightBlock
      (globalCrossingPlan (o19BuildGlobalOriginPlan (identityActionRegistrationReplayCorrespondence source) (o19IdentityOrdinalMap source)
        (cursorDerivation (columnCursor (expandedColumns result)))))
      (o19GridPairs Z Z (actorBlockTransitionCount leftBlock) (actorBlockTransitionCount rightBlock))
      (trans (o19ExpandedGlobalGrid leftBlock rightBlock (safetyBlocksOrdered safety) (safetyBlocksAdjacent safety) result)
        (sym (trans (o19GridPairsShift (transitionCount (traceBeforeBlock leftBlock)) (transitionCount (traceBeforeBlock rightBlock)) Z Z
          (actorBlockTransitionCount leftBlock) (actorBlockTransitionCount rightBlock))
          (cong2 (\a, b => o19GridPairs a b (actorBlockTransitionCount leftBlock) (actorBlockTransitionCount rightBlock))
            (plusZeroRightNeutral (transitionCount (traceBeforeBlock leftBlock))) (plusZeroRightNeutral (transitionCount (traceBeforeBlock rightBlock)))))))

module DGamma.CP5O19ExpandedWholeSpike

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRankObservationSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19ExpandedCartesianSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19CartesianColumnsSpike
import DGamma.CP5O19CartesianSitePlanSpike
import DGamma.CP5O19CartesianNumericSpike
import DGamma.CP5O19CartesianLengthSpike
import DGamma.CP5O19ActualCartesianSpike
import DGamma.CP5O19OrdinalPlanSpike
import DGamma.CP5O19WholeBlockSpike
import DGamma.CP5O19ReplayObservationSpike
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Authenticate the complete actual grid from its own column sites and the
||| native selected-prefix counts. This argument does not use a legacy body.
export
0 o19ExpandedGlobalGrid :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {left, right : name} ->
  (leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq left source) ->
  (rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq right source) ->
  (ordered : BlockBefore name key world error value nameEq keyEq source left right leftBlock rightBlock) ->
  transitionCount (betweenBlocks ordered) = 0 ->
  (result : O19ExpandedColumns name key world error value protocol nameEq keyEq source (traceBeforeBlock leftBlock)
    (o19ActionWord (actorBlockTrace leftBlock)) (o19ActionWord (actorBlockTrace rightBlock)) (o19ActionWord (traceAfterBlock rightBlock))) ->
  globalCrossingPositions (o19BuildGlobalOriginPlan (identityActionRegistrationReplayCorrespondence source) (o19IdentityOrdinalMap source)
    (cursorDerivation (columnCursor (expandedColumns result)))) =
  o19GridPairs (transitionCount (traceBeforeBlock leftBlock)) (transitionCount (traceBeforeBlock rightBlock))
    (actorBlockTransitionCount leftBlock) (actorBlockTransitionCount rightBlock)
o19ExpandedGlobalGrid {source} leftBlock rightBlock ordered exact result =
  trans (o19GlobalPlanSites (identityActionRegistrationReplayCorrespondence source) (o19IdentityOrdinalMap source)
    (cursorDerivation (columnCursor (expandedColumns result))))
    (trans (cong (o19OriginsAtSites (ordinalOrigin (o19IdentityOrdinalMap source)))
      (trans (expandedColumnSites result)
        (cong2 (o19ColumnSites (transitionCount (traceBeforeBlock leftBlock)))
          (o19ActionWordLength (actorBlockTrace leftBlock)) (o19ActionWordLength (actorBlockTrace rightBlock)))))
      (o19NumericColumnGrid (ordinalOrigin (o19IdentityOrdinalMap source)) (transitionCount (traceBeforeBlock leftBlock))
        (actorBlockTransitionCount leftBlock) (actorBlockTransitionCount rightBlock)
        (transitionCount (traceBeforeBlock leftBlock)) (transitionCount (traceBeforeBlock rightBlock))
        (\index, bound => o19IdentityOrdinalMapPoint source (transitionCount (traceBeforeBlock leftBlock) + index))
        (\index, bound => trans (o19IdentityOrdinalMapPoint source ((transitionCount (traceBeforeBlock leftBlock) + actorBlockTransitionCount leftBlock) + index))
          (cong (+ index) (sym (o19AdjacentBlockStartCount leftBlock rightBlock ordered exact))))))

export
0 o19WholeFromExpandedSelectedColumns :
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
  O19WholeBlockUnconditionalObligation name key world error value nameEq keyEq protocol swap source blocks bundle safety unique
o19WholeFromExpandedSelectedColumns nameEq keyEq protocol swap source blocks bundle safety unique result =
  MkO19WholeBlockUnconditionalObligation (expandedColumns result) count nonempty
    (o19WholeFromObservedChain nameEq keyEq protocol swap source blocks bundle safety
      (cursorTrace (columnCursor (expandedColumns result))) (cursorDerivation (columnCursor (expandedColumns result))) nonempty count localPlan)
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

||| Final right-band positions, not just crossing-node positions: the head
||| of each completed column is fixed by every later column, while the
||| previous row was the only step rotating its original end into place.
export
0 o19ColumnRightPhysicalPull : (start, width, height, index : Nat) -> LT index height ->
  o19SitesPull (o19ColumnSites start width height) (start + index) = (start + width) + index
o19ColumnRightPhysicalPull start width Z index bound = void (uninhabited bound)
o19ColumnRightPhysicalPull start width (S height) Z bound =
  trans (cong (o19SitesPull (o19ColumnSites start width (S height))) (plusZeroRightNeutral start))
    (trans (o19SitesPullAppend (o19RowSites start width) (o19ColumnSites (S start) width height) start)
      (trans (cong (o19SitesPull (o19RowSites start width)) (columnsBefore (S start) width height start reflexive))
        (trans (o19RowSitesPull start width start) (trans (o19RowPullAtStart start width) (sym (plusZeroRightNeutral (start + width)))))))
  where
    0 rowBefore : (point, w, ordinal : Nat) -> LT ordinal point -> o19RowPull point w ordinal = ordinal
    rowBefore Z w ordinal bound = void (uninhabited bound)
    rowBefore (S point) w Z bound = Refl
    rowBefore (S point) w (S ordinal) (LTESucc bound) = cong S (rowBefore point w ordinal bound)
    0 columnsBefore : (point, w, h, ordinal : Nat) -> LT ordinal point ->
      o19SitesPull (o19ColumnSites point w h) ordinal = ordinal
    columnsBefore point w Z ordinal bound = Refl
    columnsBefore point w (S h) ordinal bound =
      trans (o19SitesPullAppend (o19RowSites point w) (o19ColumnSites (S point) w h) ordinal)
        (trans (cong (o19SitesPull (o19RowSites point w)) (columnsBefore (S point) w h ordinal (lteSuccRight bound)))
          (trans (o19RowSitesPull point w ordinal) (rowBefore point w ordinal bound)))
o19ColumnRightPhysicalPull start width (S height) (S index) (LTESucc bound) =
  trans (cong (o19SitesPull (o19ColumnSites start width (S height))) (sym (plusSuccRightSucc start index)))
    (trans (o19SitesPullAppend (o19RowSites start width) (o19ColumnSites (S start) width height) (S start + index))
      (trans (cong (o19SitesPull (o19RowSites start width))
        (trans (o19ColumnRightPhysicalPull (S start) width height index bound) (cong (+ index) (plusSuccRightSucc start width))))
        (trans (o19RowSitesPull start width ((start + S width) + index))
          (trans (o19RowPullBeyond start width index)
            (trans (cong (+ index) (sym (plusSuccRightSucc start width))) (plusSuccRightSucc (start + width) index))))))

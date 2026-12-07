module DGamma.CP5O19ExpandedWholeSpike

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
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

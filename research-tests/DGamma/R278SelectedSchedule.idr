module DGamma.R278SelectedSchedule

import Data.List
import Data.List.Elem
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5O19PhysicalOriginSpike
import DGamma.CP5O19CartesianSitePlanSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19CartesianColumnsSpike
import DGamma.CP5O19CartesianLengthSpike
import DGamma.CP5O19ExpandedCartesianSpike
import DGamma.CP5O19WholeBlockSpike
import DGamma.R277SelectedColumnsCertificate

%default total
%unbound_implicits off

||| Read the native schedule from the exact selected columns. The equality
||| concerns the entire column run, not just its word, length or final cut.
public export
0 r278SelectedSchedule :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {first, sourceLast : SystemState name key value world error} -> (source : Transitions first sourceLast) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks bundle) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (selected : R277SelectedColumnsCertificate name key world error value nameEq keyEq protocol swap source blocks bundle safety unique) ->
  (whole : O19WholeBlockUnconditionalObligation name key world error value nameEq keyEq protocol swap source blocks bundle safety unique) ->
  expandedRun whole = expandedColumns (selectedColumns selected) ->
  o19CrossingSites (cursorDerivation (columnCursor (expandedRun whole))) =
    o19ColumnSites (transitionCount (traceBeforeBlock (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))))
      (actorBlockTransitionCount (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)))
      (actorBlockTransitionCount (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)))
r278SelectedSchedule nameEq keyEq protocol swap source blocks bundle safety unique selected whole sameRun =
  trans (cong (\run => o19CrossingSites (cursorDerivation (columnCursor run))) sameRun)
    (trans (expandedColumnSites (selectedColumns selected))
      (cong2 (o19ColumnSites (transitionCount (traceBeforeBlock leftBlock)))
        (o19ActionWordLength (actorBlockTrace leftBlock)) (o19ActionWordLength (actorBlockTrace rightBlock))))
  where
    0 leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorLeft swap) source
    leftBlock = decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)
    0 rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorRight swap) source
    rightBlock = decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)

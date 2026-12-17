module DGamma.R278MoveSelectedPair

import Data.List.Elem
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19CartesianColumnsSpike
import DGamma.CP5O19ExpandedCartesianSpike
import DGamma.CP5O19UntouchedCoreSpike
import DGamma.R277SelectedColumnsCertificate
import DGamma.R278MeasuredSelectionPair
import DGamma.R278ReadSelectedPair

%default total
%unbound_implicits off

||| Move the measured pair and BOTH block identifications together, along
||| an equality of column runs. Usually run is the Whole's expandedRun.
public export
0 r278MoveSelectedPair :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {first, sourceLast : SystemState name key value world error} -> (source : Transitions first sourceLast) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks bundle) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (selected : R277SelectedColumnsCertificate name key world error value nameEq keyEq protocol swap source blocks bundle safety unique) ->
  (run : O19ColumnRun name key world error value protocol nameEq keyEq source
    (traceBeforeBlock (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)))
    (o19ActionWord (actorBlockTrace (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))))
    (o19ActionWord (actorBlockTrace (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))))
    (o19ActionWord (traceAfterBlock (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))))) ->
  (sameRun : expandedColumns (selectedColumns selected) = run) ->
  (pair : R278MeasuredSelectionPair
    (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))
    (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))
    (cursorTrace (columnCursor run)) **
    (measuredBlock (fst pair) = replace {p = \runAt =>
      LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorRight swap) (cursorTrace (columnCursor runAt))}
      sameRun (reachedRight selected),
     measuredBlock (snd pair) = replace {p = \runAt =>
      LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorLeft swap) (cursorTrace (columnCursor runAt))}
      sameRun (reachedLeft selected)))
r278MoveSelectedPair nameEq keyEq protocol swap source blocks bundle safety unique selected _ Refl =
  r278ReadSelectedPair nameEq keyEq protocol swap source blocks bundle safety unique selected

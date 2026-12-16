module DGamma.R278ReadSelectedPair

import Data.List.Elem
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5O19OneSidedColumnsSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19CartesianColumnsSpike
import DGamma.CP5O19ExpandedCartesianSpike
import DGamma.CP5O19UntouchedCoreSpike
import DGamma.CP5O19ArbitraryAttachedOrderSpike
import DGamma.R277SelectedColumnsCertificate
import DGamma.R278MeasuredSelectionPair

%default total
%unbound_implicits off

||| Reuse the measurements identified by R277, on its exact columns. These
||| equations are read from the certificate, not inferred from equal widths.
public export
0 r278ReadSelectedPair :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {first, sourceLast : SystemState name key value world error} -> (source : Transitions first sourceLast) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks bundle) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (selected : R277SelectedColumnsCertificate name key world error value nameEq keyEq protocol swap source blocks bundle safety unique) ->
  (pair : R278MeasuredSelectionPair
    (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))
    (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))
    (cursorTrace (columnCursor (expandedColumns (selectedColumns selected)))) **
    (measuredBlock (fst pair) = reachedRight selected, measuredBlock (snd pair) = reachedLeft selected))
r278ReadSelectedPair nameEq keyEq protocol swap source blocks bundle safety unique selected =
  (o19MeasureSelectedAttachedPair nameEq keyEq protocol source
    (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))
    (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))
    (safetyBlocksOrdered safety) (safetyBlocksAdjacent safety) bundle unique
    (sourceLeftCore selected) (sourceSelectedRight selected) (selectedColumns selected) **
   (sym (selectedRightExact selected), sym (selectedLeftExact selected)))

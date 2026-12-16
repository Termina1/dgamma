module DGamma.R278OwnedOperation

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
import DGamma.CP5O19WholeBlockSpike
import DGamma.CP5O19ExpandedAssemblySpike
import DGamma.R277SelectedColumnsCertificate
import DGamma.R278NativeReached
import DGamma.R278OwnedDecomposition

%default total
%unbound_implicits off

||| Construct the actual operational witness, with the original selected
||| cursor's certified Whole and this constructor-owned decomposition.
||| No equality to a separately assembled operation is used or claimed.
public export
0 r278OwnedOperation :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {first, sourceLast : SystemState name key value world error} -> (source : Transitions first sourceLast) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks bundle) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  {selected : R277SelectedColumnsCertificate name key world error value nameEq keyEq protocol swap source blocks bundle safety unique} ->
  R278NativeReached name key world error value nameEq keyEq protocol swap source blocks bundle safety unique selected ->
  OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq swap source blocks bundle safety
r278OwnedOperation nameEq keyEq protocol swap source blocks bundle safety unique target =
  MkOperationalAdjacentBlockSwap
    (cursorFinal (columnCursor (expandedRun (nativeWhole target))))
    (cursorTrace (columnCursor (expandedRun (nativeWhole target))))
    (certifiedWholeBlock (o19ActualWholeBlockObligation (nativeWhole target)))
    (r278OwnedDecomposition nameEq keyEq protocol swap source blocks bundle safety unique target)
    (o19ExpandedTargetEndpoint nameEq keyEq protocol swap source blocks bundle safety unique (nativeWhole target))
    (cursorBundle (columnCursor (expandedRun (nativeWhole target))))
    (o19ExpandedTargetSameExternalInputs nameEq keyEq protocol swap source blocks bundle safety unique (nativeWhole target))

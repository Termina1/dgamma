module DGamma.R278NativeAssembly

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
import DGamma.CP5O19ReachedBlocksSpike
import DGamma.CP5O19ReachedDecompositionSpike
import DGamma.CP5O19ExpandedAssemblySpike
import DGamma.R277SelectedColumnsCertificate
import DGamma.R278NativeReached

%default total
%unbound_implicits off

||| Use both existing assembly functions on the same packages. The first
||| result is indexed by the exact cursor; the nominal second result has
||| the historical API, which does not expose a projection law.
public export
0 r278NativeAssembly :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {first, sourceLast : SystemState name key value world error} -> (source : Transitions first sourceLast) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks bundle) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  {selected : R277SelectedColumnsCertificate name key world error value nameEq keyEq protocol swap source blocks bundle safety unique} ->
  (target : R278NativeReached name key world error value nameEq keyEq protocol swap source blocks bundle safety unique selected) ->
  (ActorBlockDecomposition name key world error value nameEq keyEq targetOrder
    (cursorTrace (columnCursor (expandedRun (nativeWhole target)))),
   OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq swap source blocks bundle safety)
r278NativeAssembly nameEq keyEq protocol swap source blocks bundle safety unique target =
  (o19ExpandedTargetDecomposition nameEq keyEq protocol swap source blocks bundle safety unique (nativeWhole target) (nativeReached target),
   o19ExpandedOperationalFromPackages nameEq keyEq protocol swap source blocks bundle safety unique (nativeWhole target) (nativeReached target))

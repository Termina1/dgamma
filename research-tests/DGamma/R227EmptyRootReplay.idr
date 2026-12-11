module DGamma.R227EmptyRootReplay

import DGamma.CP3
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianColumnsSpike
import DGamma.CP5O19ActualCartesianSpike
import DGamma.CP5O19ReachedBlocksSpike
import DGamma.CP5O19ReachedDecompositionSpike
import DGamma.R227EmptyRootSyntax
import DGamma.R227ContextSites
import DGamma.R227LegacyContextWindows
import DGamma.R227LegacyContextNominal
import DGamma.R222MacroAdjacentLayout
import DGamma.R224LegacyCoordinates
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| The actual arbitrary-context nominal producer now consumes original
||| syntax admitting empty wrappers, not a caller's legacy-capital function.
public export
0 sourceEmptyWrapperNominal :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {initial, sourceFinal : SystemState name key value world error} -> (source : Transitions initial sourceFinal) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (accepted : (actor : name) -> (member : Elem actor sourceOrder) ->
    legacyEmptyWrapperSyntax (blockActorOnly (decomposedBlock blocks actor member)) = True) ->
  ActorBlockDecomposition name key world error value nameEq keyEq targetOrder (cursorTrace (contextCursor nameEq keyEq protocol swap source blocks premises safety unique (emptyWrapperLegacyBodies blocks accepted)))
sourceEmptyWrapperNominal nameEq keyEq protocol swap source blocks premises safety unique accepted = contextNominal nameEq keyEq protocol swap source blocks premises safety unique (emptyWrapperLegacyBodies blocks accepted)

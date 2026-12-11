module DGamma.R225LegacySourceConsumer

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19CartesianColumnsSpike
import DGamma.CP5O19ActualCartesianSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.R224LegacyCoordinates
import DGamma.R224LegacySyntax
import DGamma.R225LegacyLayoutProducer
import DGamma.R225LegacyMacroReplay
import DGamma.R225LegacyGeneratedConsumer
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality
import DGamma.CP5ConfluenceLocalDiamondSpike

%default total
%unbound_implicits off

||| A genuinely produced singleton chain for the migrated consumers, not a
||| new fixture. The input is only the original certified legacy syntax,
||| and the target index is the actual computed Cartesian cursor trace.
export
0 sourceLegacyMacroOne :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {initial, sourceFinal : SystemState name key value world error} -> (source : Transitions initial sourceFinal) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (syntax : (actor : name) -> (member : Elem actor sourceOrder) ->
    legacyBodySyntax (blockActorOnly (decomposedBlock blocks actor member)) = True) ->
  (run : LegacyMacroReplay name key world error value nameEq keyEq protocol (ActorPermutationStep swap ActorPermutationDone) source
    (cursorTrace (columnCursor (o19CartesianActualBlocks nameEq keyEq protocol swap source blocks premises safety unique
      ((\actor, member => legacyBodyFromSyntax (blockActorOnly (decomposedBlock blocks actor member)) (syntax actor member)) (actorLeft swap) (safetyLeftInOrder safety))
      ((\actor, member => legacyBodyFromSyntax (blockActorOnly (decomposedBlock blocks actor member)) (syntax actor member)) (actorRight swap) (safetyRightInOrder safety)))))
    (composeNameBijection (legacyChainCoordinates (cursorDerivation (columnCursor (o19CartesianActualBlocks nameEq keyEq protocol swap source blocks premises safety unique
      ((\actor, member => legacyBodyFromSyntax (blockActorOnly (decomposedBlock blocks actor member)) (syntax actor member)) (actorLeft swap) (safetyLeftInOrder safety))
      ((\actor, member => legacyBodyFromSyntax (blockActorOnly (decomposedBlock blocks actor member)) (syntax actor member)) (actorRight swap) (safetyRightInOrder safety)))))) identityNameBijection) **
    {child, parent : name} -> {component : Component key value world error} ->
    LocatedGeneratedRegistration child parent component (cursorTrace (columnCursor (o19CartesianActualBlocks nameEq keyEq protocol swap source blocks premises safety unique
      ((\actor, member => legacyBodyFromSyntax (blockActorOnly (decomposedBlock blocks actor member)) (syntax actor member)) (actorLeft swap) (safetyLeftInOrder safety))
      ((\actor, member => legacyBodyFromSyntax (blockActorOnly (decomposedBlock blocks actor member)) (syntax actor member)) (actorRight swap) (safetyRightInOrder safety))))) ->
    LocatedGeneratedRegistration child parent component source)
sourceLegacyMacroOne {name} {key} {world} {error} {value} {initial} nameEq keyEq protocol swap source blocks premises safety unique syntax =
  useChain (LegacyMacroNext (sourceLegacyCursorLayout nameEq keyEq protocol swap source blocks premises safety unique syntax) (LegacyMacroDone _))
  where
    0 useChain : {sameTarget : SystemState name key value world error} ->
      {sameTrace : Transitions initial sameTarget} -> {coords : NameBijection Nat} ->
      (run : LegacyMacroReplay name key world error value nameEq keyEq protocol (ActorPermutationStep swap ActorPermutationDone) source sameTrace coords) ->
      (result : LegacyMacroReplay name key world error value nameEq keyEq protocol (ActorPermutationStep swap ActorPermutationDone) source sameTrace coords **
        {child, parent : name} -> {component : Component key value world error} ->
        LocatedGeneratedRegistration child parent component sameTrace -> LocatedGeneratedRegistration child parent component source)
    useChain run = (run ** legacyMacroOldGeneratedOrigin run)

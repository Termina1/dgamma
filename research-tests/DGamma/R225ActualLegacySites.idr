module DGamma.R225ActualLegacySites

import DGamma.Core
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19CartesianColumnsSpike
import DGamma.CP5O19ActualCartesianSpike
import DGamma.CP5O19CartesianSitePlanSpike
import DGamma.CP5O19CartesianNumericSpike
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.CP5O19WholeBlockSpike
import DGamma.CP5O19OperationalAssemblySpike
import DGamma.R224LegacyCoordinates
import DGamma.R224LegacySyntax
import DGamma.R224LegacySourceMacro
import DGamma.R225LegacySiteFold
import DGamma.R225LegacyColumnBands
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality
import DGamma.CP5O19ReplayObservationSpike
import DGamma.R224LegacyPhysical
import DGamma.R222MacroOccurrence
import DGamma.R224LegacyEndpoint
import DGamma.R222MacroEndpoint

%default total
%unbound_implicits off

||| The original certified Cartesian execution has this backward fold.
export
0 legacyActualCursorPull :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {initial, sourceFinal : SystemState name key value world error} -> (source : Transitions initial sourceFinal) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (legacyBlocks : (actor : name) -> (member : Elem actor sourceOrder) ->
    LegacyActorOnly actor (blockBody (decomposedBlock blocks actor member))) ->
  (ordinal : Nat) -> renameBackward (legacyChainCoordinates (cursorDerivation (columnCursor (o19CartesianActualBlocks nameEq keyEq protocol swap source blocks premises safety unique
      (legacyBlocks (actorLeft swap) (safetyLeftInOrder safety))
      (legacyBlocks (actorRight swap) (safetyRightInOrder safety)))))) ordinal =
    o19SitesPull (o19ColumnSites (transitionCount (traceBeforeBlock (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))))
       (actorBlockTransitionCount (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)))
       (actorBlockTransitionCount (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)))) ordinal
legacyActualCursorPull nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks ordinal =
  trans (legacyBackwardCrossingSites (cursorDerivation (columnCursor (o19CartesianActualBlocks nameEq keyEq protocol swap source blocks premises safety unique
      (legacyBlocks (actorLeft swap) (safetyLeftInOrder safety))
      (legacyBlocks (actorRight swap) (safetyRightInOrder safety))))) ordinal)
    (cong (\points => o19SitesPull points ordinal)
      (o19CartesianActualBlocksSites nameEq keyEq protocol swap source blocks premises safety unique
      (legacyBlocks (actorLeft swap) (safetyLeftInOrder safety))
      (legacyBlocks (actorRight swap) (safetyRightInOrder safety))))

||| All four proved coordinate bands on the real computed cursor, not
||| an arbitrary trace or a supplied row word.
export
0 legacyActualCursorCoordinates :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {initial, sourceFinal : SystemState name key value world error} -> (source : Transitions initial sourceFinal) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (legacyBlocks : (actor : name) -> (member : Elem actor sourceOrder) ->
    LegacyActorOnly actor (blockBody (decomposedBlock blocks actor member))) ->
  LegacyColumnCoordinates (legacyChainCoordinates (cursorDerivation (columnCursor (o19CartesianActualBlocks nameEq keyEq protocol swap source blocks premises safety unique
      (legacyBlocks (actorLeft swap) (safetyLeftInOrder safety))
      (legacyBlocks (actorRight swap) (safetyRightInOrder safety))))))
    (transitionCount (traceBeforeBlock (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))))
    (actorBlockTransitionCount (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)))
    (actorBlockTransitionCount (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)))
legacyActualCursorCoordinates nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks =
  legacyColumnCoordinatesFromPull (legacyChainCoordinates (cursorDerivation (columnCursor (o19CartesianActualBlocks nameEq keyEq protocol swap source blocks premises safety unique
      (legacyBlocks (actorLeft swap) (safetyLeftInOrder safety))
      (legacyBlocks (actorRight swap) (safetyRightInOrder safety))))))
    (transitionCount (traceBeforeBlock (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))))
    (actorBlockTransitionCount (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)))
    (actorBlockTransitionCount (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)))
    (legacyActualCursorPull nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks)

||| On this very cursor, retain the two-way physical/typed occurrence map,
||| literal external inputs and the actual quotient endpoint, separately.
||| This does not identify the cursor with an opaque nominal return.
export
0 legacyActualCursorKernel :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {initial, sourceFinal : SystemState name key value world error} -> (source : Transitions initial sourceFinal) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (legacyBlocks : (actor : name) -> (member : Elem actor sourceOrder) ->
    LegacyActorOnly actor (blockBody (decomposedBlock blocks actor member))) ->
  MacroBoundaryKernel name key world error value nameEq keyEq identityNameBijection
    (legacyChainCoordinates (cursorDerivation (columnCursor (o19CartesianActualBlocks nameEq keyEq protocol swap source blocks premises safety unique
      (legacyBlocks (actorLeft swap) (safetyLeftInOrder safety))
      (legacyBlocks (actorRight swap) (safetyRightInOrder safety)))))) source (cursorTrace (columnCursor (o19CartesianActualBlocks nameEq keyEq protocol swap source blocks premises safety unique
      (legacyBlocks (actorLeft swap) (safetyLeftInOrder safety))
      (legacyBlocks (actorRight swap) (safetyRightInOrder safety)))))
legacyActualCursorKernel nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks =
  MkMacroBoundaryKernel
    (legacyChainTransport (cursorDerivation (columnCursor (o19CartesianActualBlocks nameEq keyEq protocol swap source blocks premises safety unique
      (legacyBlocks (actorLeft swap) (safetyLeftInOrder safety))
      (legacyBlocks (actorRight swap) (safetyRightInOrder safety))))))
    (o19ActualTargetSameExternalInputs nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks)
    (legacyIdentityEndpoint nameEq keyEq (o19ActualTargetEndpoint nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks))

||| Source-syntax entry to the actual cursor numeric bands.
export
0 legacySyntaxCursorCoordinates :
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
  LegacyColumnCoordinates (legacyChainCoordinates (cursorDerivation (columnCursor (o19CartesianActualBlocks nameEq keyEq protocol swap source blocks premises safety unique
      ((\actor, member => legacyBodyFromSyntax (blockActorOnly (decomposedBlock blocks actor member)) (syntax actor member)) (actorLeft swap) (safetyLeftInOrder safety))
      ((\actor, member => legacyBodyFromSyntax (blockActorOnly (decomposedBlock blocks actor member)) (syntax actor member)) (actorRight swap) (safetyRightInOrder safety))))))
    (transitionCount (traceBeforeBlock (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))))
    (actorBlockTransitionCount (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)))
    (actorBlockTransitionCount (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)))
legacySyntaxCursorCoordinates nameEq keyEq protocol swap source blocks premises safety unique syntax =
  legacyActualCursorCoordinates nameEq keyEq protocol swap source blocks premises safety unique
    (\actor, member => legacyBodyFromSyntax (blockActorOnly (decomposedBlock blocks actor member)) (syntax actor member))

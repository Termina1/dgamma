module DGamma.R227LegacyStageSource

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19CartesianColumnsSpike
import DGamma.CP5O19ActualCartesianSpike
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.R224LegacySyntax
import DGamma.R224LegacyCoordinates
import DGamma.R225LegacySourceConsumer
import DGamma.R225LegacyMacroReplay
import DGamma.R225LegacyLayoutProducer
import DGamma.R227LegacyContextWindows
import DGamma.R227NativeLegacyStages
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Attach the actual Cartesian native derivation to the unchanged R225 source-produced singleton.
public export
0 sourceLegacyStageReady :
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
  NativeLegacyStages (fst (sourceLegacyMacroOne nameEq keyEq protocol swap source blocks premises safety unique syntax))
sourceLegacyStageReady nameEq keyEq protocol swap source blocks premises safety unique syntax =
  legacySingletonNativeStages (fst (sourceLegacyMacroOne nameEq keyEq protocol swap source blocks premises safety unique syntax)) (cursorDerivation (contextCursor nameEq keyEq protocol swap source blocks premises safety unique (\actor, member => legacyBodyFromSyntax (blockActorOnly (decomposedBlock blocks actor member)) (syntax actor member))))

||| Compute source-stage and actual compensation agreement on the output of the source-produced legacy singleton.
export
0 sourceLegacyStageCompensation :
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
  (actor : name) -> (stage : IteratorStage name key world error value actor (cursorTrace (contextCursor nameEq keyEq protocol swap source blocks premises safety unique (\actor, member => legacyBodyFromSyntax (blockActorOnly (decomposedBlock blocks actor member)) (syntax actor member))))) ->
  (origin : IteratorStage name key world error value actor source ** (input : EffectState name key value world) ->
    (iteratorStageOutcome stage input = iteratorStageOutcome origin input,
     runStageWithCompensation stage input = runStageWithCompensation origin input))
sourceLegacyStageCompensation nameEq keyEq protocol swap source blocks premises safety unique syntax actor stage =
  readNativeLegacyCompensation (sourceLegacyStageReady nameEq keyEq protocol swap source blocks premises safety unique syntax) actor stage

||| Genuine iterator/forward/yielded generator maps on the returned trace, in identity-name scope.
export
0 sourceLegacyStageGenerator :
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
  (observedKeyEq : DecEq key) -> (actor : name) -> (generator : TraceEffectGenerator name key world error value actor (cursorTrace (contextCursor nameEq keyEq protocol swap source blocks premises safety unique (\actor, member => legacyBodyFromSyntax (blockActorOnly (decomposedBlock blocks actor member)) (syntax actor member))))) ->
  (original : TraceEffectGenerator name key world error value actor source ** PartialMapsRelated (EffectStateEquivalence observedKeyEq)
    (traceGeneratorMap original) (traceGeneratorMap generator))
sourceLegacyStageGenerator nameEq keyEq protocol swap source blocks premises safety unique syntax observedKeyEq actor generator =
  readNativeLegacyGenerator (sourceLegacyStageReady nameEq keyEq protocol swap source blocks premises safety unique syntax) observedKeyEq actor generator

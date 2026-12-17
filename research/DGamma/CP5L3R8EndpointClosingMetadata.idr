module DGamma.CP5L3R8EndpointClosingMetadata

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5ImmutableBirthMetadataSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| If a classified discard is still physically present, recover both
||| immutable fields from the actual original endpoint using uniqueness.
||| No endpoint-withdrawn membership or opposite discard is required.
export
0 l3r8EndpointClosingMetadata :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {protocol : RegistrationProtocol key value world error} ->
  {initial, finalState : SystemState name key value world error} ->
  (tape : Transitions initial finalState) ->
  (premises : CanonicalizationPremises name key world error value protocol nameEq keyEq tape) ->
  (0 unique : UniqueRawNameInsertions name key world error value nameEq keyEq tape) ->
  {stamp : RegistrationGeneration name} ->
  (closed : DeletedGenerationClassification name key world error value nameEq tape stamp) ->
  (fiber : Fiber name key value world error) ->
  (0 found : lookupFiber @{nameEq} (generationName stamp) (registry finalState) = Just fiber) ->
  (fiberParent fiber, fiberComponent fiber) = (ChildOf (deletedParent closed), deletedComponent closed)
l3r8EndpointClosingMetadata {name} {key} {world} {error} {value}
  nameEq keyEq tape premises unique {stamp}
  (MkDeletedGenerationClassification parent component
    (MkLocatedGeneratedRegistration before afterState prefixTape step tailTape actionExact split) exact closes) fiber found =
  sym (currentBirthMetadataAtPrefix name key world error value nameEq keyEq tape tape NoTransitions
    (currentBirthTraceAppendEmpty name key world error value tape)
    (replayAligned (chainReplayCapital premises)) (replayInitialEmpty (chainReplayCapital premises)) unique
    (generationName stamp) stamp
    (MkCurrentGenerationBirth (ChildOf parent) component
      (MkLocatedActionOccurrence before afterState prefixTape step tailTape actionExact split) (sym exact)) fiber found)

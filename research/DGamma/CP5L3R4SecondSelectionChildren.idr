module DGamma.CP5L3R4SecondSelectionChildren

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5L3R4ObservedChild
import DGamma.CP5L3R4SecondSelectionLoss
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| At a real second selection, inspect the original registry: it is
||| childless, or a particular present original child was lost in the first
||| step. The right branch returns both actual lookup and withdrawal evidence.
export
0 l3r4SecondSelectionOriginalChildren :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, finalState : SystemState name key value world error} ->
  (trace : Transitions initial finalState) ->
  (premises : CanonicalizationPremises name key world error value protocol nameEq keyEq trace) ->
  (0 unique : UniqueRawNameInsertions name key world error value nameEq keyEq trace) ->
  (first : DeletableClosingEpisode name key world error value nameEq keyEq trace) ->
  (firstStep : DeletionChainStep name key world error value protocol nameEq keyEq trace premises first) ->
  (next : DeletableClosingEpisode name key world error value nameEq keyEq (survivingTrace (deletionResult firstStep))) ->
  (nextStep : DeletionChainStep name key world error value protocol nameEq keyEq
    (survivingTrace (deletionResult firstStep)) (nextPremises firstStep) next) ->
  (stamp : RegistrationGeneration name) -> (0 selected : Elem stamp (selectedRegistrations next)) ->
  (survivorFiber : Fiber name key value world error) ->
  (0 survivorFound : lookupFiber {name} {key} {value} {world} {error} @{nameEq} (generationName stamp)
    (registry (survivingFinal (deletionResult firstStep))) = Just survivorFiber) ->
  Either (hasChild {name} {key} {value} {world} {error} @{nameEq} (generationName stamp) (registry finalState) = False)
    (child : name ** fiber : Fiber name key value world error **
      (lookupFiber {name} {key} {value} {world} {error} @{nameEq} child (registry finalState) = Just fiber,
       fiberParent fiber = ChildOf (generationName stamp),
       Elem child (endpointWithdrawnNames (deletionEndpoint firstStep))))
l3r4SecondSelectionOriginalChildren {finalState} nameEq keyEq protocol trace premises unique first firstStep next nextStep
  stamp selected survivorFiber survivorFound =
    case l3r4ReadOriginalChild nameEq (generationName stamp) (registry finalState) of
      Left childless => Left childless
      Right (child ** fiber ** (found, parentAt)) =>
        Right (child ** fiber ** (found, parentAt,
          l3r4SecondSelectionLostChild nameEq keyEq protocol trace premises unique first firstStep next nextStep
            stamp selected survivorFiber survivorFound child fiber found parentAt))

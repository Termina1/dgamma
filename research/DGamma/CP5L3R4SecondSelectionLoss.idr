module DGamma.CP5L3R4SecondSelectionLoss

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5L3R4EarlierChildLoss
import DGamma.CP5L3R4NextSelectionChildless
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Any original resident child of an actually present second-selected
||| survivor row must have been withdrawn by the first real deletion.
||| This is the earliest loss boundary, not a backwards frame theorem.
export
0 l3r4SecondSelectionLostChild :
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
  (child : name) -> (originalChild : Fiber name key value world error) ->
  (0 originalFound : lookupFiber {name} {key} {value} {world} {error} @{nameEq} child
    (registry finalState) = Just originalChild) ->
  (0 originalParent : fiberParent originalChild = ChildOf (generationName stamp)) ->
  Elem child (endpointWithdrawnNames (deletionEndpoint firstStep))
l3r4SecondSelectionLostChild nameEq keyEq protocol trace premises unique first firstStep next nextStep
  stamp selected survivorFiber survivorFound child originalChild originalFound originalParent =
    l3r4ChildLostInWithdrawal nameEq keyEq (deletionEndpoint firstStep) (generationName stamp) child
      originalChild originalFound originalParent
      (l3r4NextSelectionChildless nameEq keyEq protocol trace premises unique first firstStep next nextStep
        stamp selected survivorFiber survivorFound)

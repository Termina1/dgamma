module DGamma.CP5L3R4NextSelectionChildless

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5L3R1FirstDeletionChildless
import DGamma.CP5L3R4HistoryOriginalCurrent
import DGamma.CP5UniqueRawNameDeletion
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Two consecutive actual steps: an observed survivor row at the second
||| selected stamp is childless on the first step's survivor. Uniqueness on
||| the survivor is derived from the first deletion occurrence certificate.
export
0 l3r4NextSelectionChildless :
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
  hasChild {name} {key} {value} {world} {error} @{nameEq} (generationName stamp)
    (registry (survivingFinal (deletionResult firstStep))) = False
l3r4NextSelectionChildless {name} {key} {world} {error} {value} nameEq keyEq protocol trace premises unique first firstStep next nextStep
  stamp selected survivorFiber survivorFound =
    l3r1FirstSelectionChildless protocol nameEq keyEq
      (ClosingFreeDeletionStep (survivingTrace (deletionResult firstStep)) (nextPremises firstStep) next nextStep
        (survivingTrace (deletionResult nextStep)) (ClosingFreeDeletionDone (survivingTrace (deletionResult nextStep))))
      (generationName stamp) stamp
      (l3r4HistoryOriginalCurrent nameEq keyEq (survivingTrace (deletionResult firstStep)) (nextPremises firstStep)
        (uniqueInsertionsAfterDeletionDerivation name key world error value nameEq keyEq protocol
          (ClosingFreeDeletionStep trace premises first firstStep
            (survivingTrace (deletionResult firstStep)) (ClosingFreeDeletionDone (survivingTrace (deletionResult firstStep)))) unique)
        (ClosingFreeDeletionStep (survivingTrace (deletionResult firstStep)) (nextPremises firstStep) next nextStep
          (survivingTrace (deletionResult nextStep)) (ClosingFreeDeletionDone (survivingTrace (deletionResult nextStep))))
        stamp (replace {p = Elem stamp} (sym (appendNilRightNeutral (selectedRegistrations next))) selected)
        survivorFiber survivorFound)
      selected

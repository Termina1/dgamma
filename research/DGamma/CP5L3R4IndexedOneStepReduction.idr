module DGamma.CP5L3R4IndexedOneStepReduction

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5L3R1FirstDeletionChildless
import DGamma.CP5L3R4SelectedHistory
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Refine the Step/Done producer for actual consumers: the outer constructor
||| exposes the exact survivor trace, endpoint and accounting by conversion.
||| Only the classified-history field depends on the list traversal, so these
||| indices do not become stuck on a case over that traversal's result.
public export
0 l3r4IndexedOneStepReduction :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, finalState : SystemState name key value world error} ->
  (trace : Transitions initial finalState) ->
  (premises : CanonicalizationPremises name key world error value protocol nameEq keyEq trace) ->
  (candidate : DeletableClosingEpisode name key world error value nameEq keyEq trace) ->
  (step : DeletionChainStep name key world error value protocol nameEq keyEq trace premises candidate) ->
  (0 closed : NoClosingEpisodes name key world error value nameEq keyEq (survivingTrace (deletionResult step))) ->
  (reduction : ClosingFreeReduction name key world error value protocol nameEq keyEq trace **
    endpointWithdrawnGenerations (cumulativeEndpoint reduction) =
      l3r1FirstDeletionGenerations (reductionDeletionDerivation reduction))
l3r4IndexedOneStepReduction nameEq keyEq protocol trace premises candidate step closed =
  (MkClosingFreeReduction (survivingFinal (deletionResult step))
    (survivingTrace (deletionResult step)) (nextPremises step) closed
    (deletionSameExternalInputs step) (deletionReplayCorrespondence step)
    (ClosingFreeDeletionStep trace premises candidate step
      (survivingTrace (deletionResult step))
      (ClosingFreeDeletionDone (survivingTrace (deletionResult step))))
    (DPair.fst (l3r4ClassifySelectedHistory nameEq trace (selectedRegistrations candidate)
      (deletionGenerationClassified step))) (deletionEndpoint step)
    (trans (DPair.snd (l3r4ClassifySelectedHistory nameEq trace (selectedRegistrations candidate)
      (deletionGenerationClassified step))) (sym (deletionWithdrawnGenerationsExact step)))
    (deletionRegistrationAccounting step)
   ** deletionWithdrawnGenerationsExact step)

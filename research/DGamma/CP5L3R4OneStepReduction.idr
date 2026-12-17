module DGamma.CP5L3R4OneStepReduction

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5L3R1FirstDeletionChildless
import DGamma.CP5L3R4SelectedHistory
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| The one-step O11 branch, assembled from the real enriched step. Its
||| result owns a Step/Done derivation and the exact first-selection readback;
||| closing-freedom concerns the surviving tape, not original childlessness.
export
0 l3r4OneStepReduction :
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
l3r4OneStepReduction nameEq keyEq protocol trace premises candidate step closed =
  case l3r4ClassifySelectedHistory nameEq trace (selectedRegistrations candidate)
    (deletionGenerationClassified step) of
    (history ** exact) =>
      (MkClosingFreeReduction (survivingFinal (deletionResult step))
        (survivingTrace (deletionResult step)) (nextPremises step) closed
        (deletionSameExternalInputs step) (deletionReplayCorrespondence step)
        (ClosingFreeDeletionStep trace premises candidate step
          (survivingTrace (deletionResult step))
          (ClosingFreeDeletionDone (survivingTrace (deletionResult step))))
        history (deletionEndpoint step)
        (trans exact (sym (deletionWithdrawnGenerationsExact step)))
        (deletionRegistrationAccounting step)
       ** deletionWithdrawnGenerationsExact step)

module DGamma.CP5L3R4OneStepCanonicalInputs

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5L3R4IndexedOneStepReduction
import DGamma.CP5L3R1FirstDeletionChildless
import DGamma.CP5L3R4SelectedHistory
import Data.List
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Input class for the composite one-step producer. Later phases refer to
||| the exact reduction made from the step, not to an arbitrary reduction or
||| canonical endpoint. No first-selection certificate is an input field.
public export
record OneStepCanonicalInputs
  (name, key, world, error : Type) (value : key -> Type)
  (protocol : RegistrationProtocol key value world error)
  (nameEq : DecEq name) (keyEq : DecEq key)
  {initial, finalState : SystemState name key value world error}
  (trace : Transitions initial finalState) where
  constructor MkOneStepCanonicalInputs
  sourcePremises : CanonicalizationPremises name key world error value protocol nameEq keyEq trace
  onlyCandidate : DeletableClosingEpisode name key world error value nameEq keyEq trace
  onlyStep : DeletionChainStep name key world error value protocol nameEq keyEq trace sourcePremises onlyCandidate
  0 onlySurvivorClosed : NoClosingEpisodes name key world error value nameEq keyEq
    (survivingTrace (deletionResult onlyStep))
  onlyOrdering : SupportOrderingCapital name key world error value nameEq keyEq
    (survivingFinal (deletionResult onlyStep))
  onlySorted : SortedClosingFreeTrace name key world error value protocol nameEq keyEq
    (survivingTrace (deletionResult onlyStep)) onlyOrdering
  onlySupportTransport : CanonicalSupportTransport name key world error value nameEq keyEq finalState
    (survivingFinal (deletionResult onlyStep)) (deletionEndpoint onlyStep) (orderedSupportNames onlyOrdering)
  onlyAccounting : OneTraceOrchestrationAccounting name key world error value protocol nameEq keyEq trace
    (DPair.fst (l3r4IndexedOneStepReduction nameEq keyEq protocol trace
      sourcePremises onlyCandidate onlyStep onlySurvivorClosed)) onlyOrdering onlySorted

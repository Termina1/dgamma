module DGamma.CP5L3R4FirstCanonicalCapital

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5L3R1FirstDeletionChildless
import DGamma.CP5L3R4CanonicalHistory
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Thread the exact reduction/first-history result of a producer through its
||| own ordering, sorting, support transport and orchestration accounting.
||| No arbitrary first-history equality for a canonical schedule is assumed.
export
0 l3r4FirstCanonicalCapital :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, finalState : SystemState name key value world error} ->
  (trace : Transitions initial finalState) ->
  (premises : CanonicalizationPremises name key world error value protocol nameEq keyEq trace) ->
  (produced : (reduction : ClosingFreeReduction name key world error value protocol nameEq keyEq trace **
    endpointWithdrawnGenerations (cumulativeEndpoint reduction) =
      l3r1FirstDeletionGenerations (reductionDeletionDerivation reduction))) ->
  (ordering : SupportOrderingCapital name key world error value nameEq keyEq
    (reducedFinal (DPair.fst produced))) ->
  (sorted : SortedClosingFreeTrace name key world error value protocol nameEq keyEq
    (reducedTrace (DPair.fst produced)) ordering) ->
  (transport : CanonicalSupportTransport name key world error value nameEq keyEq finalState
    (reducedFinal (DPair.fst produced)) (cumulativeEndpoint (DPair.fst produced)) (orderedSupportNames ordering)) ->
  (accounting : OneTraceOrchestrationAccounting name key world error value protocol nameEq keyEq
    trace (DPair.fst produced) ordering sorted) ->
  (capital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq trace **
    endpointWithdrawnGenerations (canonicalEndpoint (canonicalSchedule capital)) =
      l3r1FirstDeletionGenerations (reductionDeletionDerivation (capitalReduction capital)))
l3r4FirstCanonicalCapital nameEq keyEq protocol trace premises (reduction ** exact) ordering sorted transport accounting =
  (independentCanonicalScheduleSpike nameEq keyEq protocol trace premises reduction ordering sorted transport accounting
   ** trans (l3r4CanonicalWithdrawalsExact
      (independentCanonicalScheduleSpike nameEq keyEq protocol trace premises reduction ordering sorted transport accounting)) exact)

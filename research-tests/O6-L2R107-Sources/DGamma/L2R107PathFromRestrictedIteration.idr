module DGamma.L2R107PathFromRestrictedIteration

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5UniqueRawNameInsertions
import DGamma.L2R103PhysicalDiscoveryResult
import DGamma.L2R105AdvanceInput
import DGamma.L2R105DiscoveryInput
import DGamma.L2R105RestrictedIteration
import DGamma.L2R105RunInput
import DGamma.L2R105SuccessAsResult
import DGamma.L2R105TrialSuccess
import DGamma.L2R106RequestAt
import DGamma.L2R106UnslottedInput
import DGamma.L2R106WithoutSlot
import DGamma.L2R107SelectedStep
import DGamma.L2R107SelectedPath

%default total
%unbound_implicits off

||| Drop only the request ordinal at each state. Every path edge uses
||| the successful answer and literal equation already in the itinerary.
export
0 pathFromRestrictedIteration : {0 ne, initialName : DecEq Nat} -> {0 ke, initialKey : DecEq Bool} ->
  {0 initial : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 request, terminal : DiscoveryInput initialName initialKey initial} -> {0 successes : Nat} ->
  (0 itinerary : RestrictedIteration ne ke request terminal successes) ->
  SelectedPath ne ke (withoutSlot request) (withoutSlot terminal) successes
pathFromRestrictedIteration (IterationStopped _ _ _) = PathDone
pathFromRestrictedIteration {request} (IterationStep success literal later) =
  PathNext (eraseRequestSlot request success literal) (pathFromRestrictedIteration later)
  where
    0 eraseRequestSlot : (0 original : DiscoveryInput initialName initialKey initial) ->
      (0 accepted : TrialSuccess ne ke (inputTape original) (inputSlot original)) ->
      (0 literalCall : runInput ne ke original = successAsResult (inputTape original) accepted) ->
      SelectedStep ne ke (withoutSlot original) (inputSlot original) (withoutSlot (advanceInput original accepted))
    eraseRequestSlot (MkDiscoveryInput _ _ _ _ _ _) accepted literalCall = LiteralStep accepted literalCall

module DGamma.L2R106IterationWholeObservations

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R105AdvanceInput
import DGamma.L2R105DiscoveryInput
import DGamma.L2R105RejectedDiscovery
import DGamma.L2R105RestrictedIteration
import DGamma.L2R105RunInput
import DGamma.L2R105SuccessAsResult
import DGamma.L2R105TrialSuccess
import DGamma.L2R106ComposeExternal
import DGamma.L2R106ReflexiveExternal
import DGamma.L2R106StepWholeObservations

%default total
%unbound_implicits off

||| Compose the real intermediate tapes and endpoint observations in
||| itinerary order, without observing or executing any action again.
export
0 iterationWholeObservations : {0 ne : DecEq Nat} -> {0 ke : DecEq Bool} ->
  {0 initialName : DecEq Nat} -> {0 initialKey : DecEq Bool} ->
  {0 initial : SystemState Nat Bool (\_ => Unit) Unit String} -> (observe : DecEq Nat) ->
  {0 request, terminal : DiscoveryInput initialName initialKey initial} -> {0 successes : Nat} ->
  RestrictedIteration ne ke request terminal successes ->
  (SameExternalOrchestration observe (inputTape request) (inputTape terminal),
    runtimeSnapshot (inputDestination request) = runtimeSnapshot (inputDestination terminal))
iterationWholeObservations observe {request} (IterationStopped _ _ _) = (reflexiveExternal observe (inputTape request), Refl)
iterationWholeObservations observe {request} (IterationStep success _ later) =
  case stepWholeObservations observe request success of
    (oneAlignment, oneSnapshot) => case iterationWholeObservations observe later of
      (tailAlignment, tailSnapshot) => (composeExternal oneAlignment tailAlignment, trans oneSnapshot tailSnapshot)

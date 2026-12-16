module DGamma.L2R105IterationWithinCount

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R105AdvanceInput
import DGamma.L2R105RejectedDiscovery
import DGamma.L2R105RunInput
import DGamma.L2R105SuccessAsResult
import DGamma.L2R105TrialSuccess
import DGamma.L2R105DiscoveryInput
import DGamma.L2R105LastSuccessInside
import DGamma.L2R105RestrictedIteration

%default total
%unbound_implicits off

||| Every checked itinerary has at most the default number of successes,
||| including itineraries constructed with a larger admissible bound.
export
0 iterationWithinCount : {0 ne : DecEq Nat} -> {0 ke : DecEq Bool} ->
  {0 initialName : DecEq Nat} -> {0 initialKey : DecEq Bool} ->
  {0 initial : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 request, terminal : DiscoveryInput initialName initialKey initial} -> {0 successes : Nat} ->
  RestrictedIteration ne ke request terminal successes ->
  LTE successes (transitionCount (inputTape request) `minus` inputSlot request)
iterationWithinCount (IterationStopped _ _ _) = LTEZero
iterationWithinCount {request} {successes = S earlier} itinerary =
  replace {p = \n => LTE n (transitionCount (inputTape request) `minus` inputSlot request)}
    (minusPlus (inputSlot request))
    (minusLteMonotone {p = inputSlot request}
      (replace {p = \n => LTE n (transitionCount (inputTape request))}
        (plusSuccRightSucc (inputSlot request) earlier) (lastSuccessInside itinerary)))

module DGamma.L2R105LastSuccessInside

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R105AdvanceCount
import DGamma.L2R105AdvanceInput
import DGamma.L2R105AdvanceSlot
import DGamma.L2R105RejectedDiscovery
import DGamma.L2R105RunInput
import DGamma.L2R105SuccessAsResult
import DGamma.L2R105DiscoveryInput
import DGamma.L2R105RestrictedIteration
import DGamma.L2R105RootSlotInside
import DGamma.L2R105TrialSuccess

%default total
%unbound_implicits off

||| A positive itinerary's last successful request lies strictly inside
||| the common count, on the arithmetic ordinal implied by its length.
export
0 lastSuccessInside : {0 ne : DecEq Nat} -> {0 ke : DecEq Bool} ->
  {0 initialName : DecEq Nat} -> {0 initialKey : DecEq Bool} ->
  {0 initial : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 request, terminal : DiscoveryInput initialName initialKey initial} -> {0 earlier : Nat} ->
  RestrictedIteration ne ke request terminal (S earlier) ->
  LT (inputSlot request + earlier) (transitionCount (inputTape request))
lastSuccessInside {request} (IterationStep success _ (IterationStopped _ _ _)) =
  replace {p = \slot => LT slot (transitionCount (inputTape request))}
    (sym (plusZeroRightNeutral (inputSlot request))) (rootSlotInside (successfulBirth success))
lastSuccessInside {request} (IterationStep success _ later@(IterationStep {successes} _ _ _)) =
  replace {p = LT (inputSlot request + S successes)} (sym (advanceCount request success))
    (replace {p = \slot => LT slot (transitionCount (inputTape (advanceInput request success)))}
      (trans (cong (+ successes) (advanceSlot request success)) (plusSuccRightSucc (inputSlot request) successes))
      (lastSuccessInside later))

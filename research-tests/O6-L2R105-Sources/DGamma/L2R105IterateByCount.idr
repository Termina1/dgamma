module DGamma.L2R105IterateByCount

import Data.DPair
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R105CountMinusBound
import DGamma.L2R105DiscoveryInput
import DGamma.L2R105IterateLiteral
import DGamma.L2R105RestrictedIteration

%default total
%unbound_implicits off

||| Run the restricted iteration from the caller's first requested slot.
||| At most count minus slot successful advances are possible. Outside
||| initial requests still take their literal R103 stop, not an early exit.
export
iterateByCount : (ne : DecEq Nat) -> (ke : DecEq Bool) ->
  {0 initialName : DecEq Nat} -> {0 initialKey : DecEq Bool} ->
  {0 initial : SystemState Nat Bool (\_ => Unit) Unit String} -> (request : DiscoveryInput initialName initialKey initial) ->
  (terminal : DiscoveryInput initialName initialKey initial **
    (successes : Nat ** RestrictedIteration ne ke request terminal successes))
iterateByCount ne ke request = go (transitionCount (inputTape request)) Refl
  where
    go : (count : Nat) -> (0 exact : count = transitionCount (inputTape request)) ->
      (terminal : DiscoveryInput initialName initialKey initial **
        (successes : Nat ** RestrictedIteration ne ke request terminal successes))
    go count exact = iterateLiteral ne ke (count `minus` inputSlot request) request
      (replace {p = \n => LTE n (inputSlot request + (count `minus` inputSlot request))} exact (countMinusBound count (inputSlot request)))

module DGamma.L2R105AdvanceBound

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R105AdvanceCount
import DGamma.L2R105AdvanceInput
import DGamma.L2R105AdvanceSlot
import DGamma.L2R105DiscoveryInput
import DGamma.L2R105TrialSuccess

%default total
%unbound_implicits off

||| One slot is used up, one unit of budget is consumed, and the count
||| on the literal successor tape has not changed.
export
0 advanceBound : {0 ne : DecEq Nat} -> {0 ke : DecEq Bool} ->
  {0 initialName : DecEq Nat} -> {0 initialKey : DecEq Bool} ->
  {0 initial : SystemState Nat Bool (\_ => Unit) Unit String} -> (request : DiscoveryInput initialName initialKey initial) ->
  (success : TrialSuccess ne ke (inputTape request) (inputSlot request)) -> (remaining : Nat) ->
  (0 before : LTE (transitionCount (inputTape request)) (inputSlot request + S remaining)) ->
  LTE (transitionCount (inputTape (advanceInput request success)))
      (inputSlot (advanceInput request success) + remaining)
advanceBound request success remaining before =
  replace {p = \n => LTE n (inputSlot (advanceInput request success) + remaining)} (advanceCount request success)
    (replace {p = LTE (transitionCount (inputTape request))}
      (trans (sym (plusSuccRightSucc (inputSlot request) remaining)) (cong (+ remaining) (sym (advanceSlot request success)))) before)

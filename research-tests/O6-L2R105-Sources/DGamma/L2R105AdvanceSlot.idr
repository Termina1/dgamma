module DGamma.L2R105AdvanceSlot

import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R105AdvanceInput
import DGamma.L2R105DiscoveryInput
import DGamma.L2R105TrialSuccess

%default total
%unbound_implicits off

export
0 advanceSlot : {0 ne : DecEq Nat} -> {0 ke : DecEq Bool} ->
  {0 initialName : DecEq Nat} -> {0 initialKey : DecEq Bool} ->
  {0 initial : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (request : DiscoveryInput initialName initialKey initial) ->
  (success : TrialSuccess ne ke (inputTape request) (inputSlot request)) ->
  inputSlot (advanceInput request success) = S (inputSlot request)
advanceSlot _ (MkTrialSuccess _ _ _ _ _) = Refl

module DGamma.L2R106UnslottedRetarget

import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R105DiscoveryInput
import DGamma.L2R105RetargetInput
import DGamma.L2R106UnslottedInput
import DGamma.L2R106RequestAt
import DGamma.L2R106WithoutSlot

%default total
%unbound_implicits off

||| Varying the projected terminal ordinal changes literally nothing else.
export
0 unslottedRetarget : {0 initialName : DecEq Nat} -> {0 initialKey : DecEq Bool} ->
  {0 initial : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (source : DiscoveryInput initialName initialKey initial) -> (slot : Nat) ->
  requestAt (withoutSlot source) slot = retargetInput source slot
unslottedRetarget source slot = Refl

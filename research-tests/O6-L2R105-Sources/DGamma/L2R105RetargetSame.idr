module DGamma.L2R105RetargetSame

import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R105DiscoveryInput
import DGamma.L2R105RetargetInput

%default total
%unbound_implicits off

export
0 retargetSame : {0 initialName : DecEq Nat} -> {0 initialKey : DecEq Bool} ->
  {0 initial : SystemState Nat Bool (\_ => Unit) Unit String} -> (request : DiscoveryInput initialName initialKey initial) ->
  retargetInput request (inputSlot request) = request
retargetSame (MkDiscoveryInput _ _ _ _ _ _) = Refl

module DGamma.L2R105RetargetInput

import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R105DiscoveryInput

%default total
%unbound_implicits off

||| Vary just the ordinal, keeping the exact runtime tape and trail,
||| initial validity, and initial dictionaries and uniqueness.
public export
0 retargetInput : {0 initialName : DecEq Nat} -> {0 initialKey : DecEq Bool} ->
  {0 initial : SystemState Nat Bool (\_ => Unit) Unit String} ->
  DiscoveryInput initialName initialKey initial -> Nat -> DiscoveryInput initialName initialKey initial
retargetInput request slot = MkDiscoveryInput (inputDestination request) (inputTape request)
  (inputTrail request) slot (inputValid request) (inputUnique request)

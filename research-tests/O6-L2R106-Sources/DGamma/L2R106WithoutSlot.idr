module DGamma.L2R106WithoutSlot

import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R105DiscoveryInput
import DGamma.L2R106UnslottedInput

%default total
%unbound_implicits off

public export
withoutSlot : {0 initialName : DecEq Nat} -> {0 initialKey : DecEq Bool} ->
  {0 initial : SystemState Nat Bool (\_ => Unit) Unit String} ->
  DiscoveryInput initialName initialKey initial -> UnslottedInput initialName initialKey initial
withoutSlot source = MkUnslottedInput (inputDestination source) (inputTape source)
  (inputTrail source) (inputValid source) (inputUnique source)

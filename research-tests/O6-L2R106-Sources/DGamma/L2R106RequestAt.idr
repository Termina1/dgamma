module DGamma.L2R106RequestAt

import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R105DiscoveryInput
import DGamma.L2R106UnslottedInput

%default total
%unbound_implicits off

public export
requestAt : {0 initialName : DecEq Nat} -> {0 initialKey : DecEq Bool} ->
  {0 initial : SystemState Nat Bool (\_ => Unit) Unit String} ->
  UnslottedInput initialName initialKey initial -> Nat -> DiscoveryInput initialName initialKey initial
requestAt source slot = MkDiscoveryInput (tapeDestination source) (checkedTape source)
  (availability source) slot (initialValid source) (tapeUnique source)

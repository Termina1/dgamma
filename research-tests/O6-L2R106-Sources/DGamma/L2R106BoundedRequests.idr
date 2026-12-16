module DGamma.L2R106BoundedRequests

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R105DiscoveryInput
import DGamma.L2R106UnslottedInput
import DGamma.L2R106SlotFreeIteration

%default total
%unbound_implicits off

||| There is no tested coordinate in the no-Five branch. Otherwise the
||| actual tested endpoint has advanced once per success within the bound.
public export
0 BoundedRequests : {0 ne : DecEq Nat} -> {0 ke : DecEq Bool} ->
  {0 initialName : DecEq Nat} -> {0 initialKey : DecEq Bool} ->
  {0 initial : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 source, reached : UnslottedInput initialName initialKey initial} -> {0 successes : Nat} ->
  SlotFreeIteration ne ke source reached successes -> Type
BoundedRequests (InitialFiveAbsent _) = Unit
BoundedRequests {source} {successes} (IteratedFromFive j _ terminal _) =
  (inputSlot terminal = (j + 5) + successes,
    LTE successes (transitionCount (checkedTape source) `minus` (j + 5)))

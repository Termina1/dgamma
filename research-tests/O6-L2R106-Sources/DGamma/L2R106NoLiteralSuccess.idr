module DGamma.L2R106NoLiteralSuccess

import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R105DiscoveryInput
import DGamma.L2R105RunInput
import DGamma.L2R105SuccessAsResult
import DGamma.L2R105TrialSuccess
import DGamma.L2R106UnslottedInput
import DGamma.L2R106RequestAt

%default total
%unbound_implicits off

||| Change only the physical request. Neither the tape, its runtime trail,
||| the initial decisions, nor the scanner decisions vary in this claim.
public export
0 NoLiteralSuccess : (ne : DecEq Nat) -> (ke : DecEq Bool) ->
  {0 initialName : DecEq Nat} -> {0 initialKey : DecEq Bool} ->
  {0 initial : SystemState Nat Bool (\_ => Unit) Unit String} ->
  UnslottedInput initialName initialKey initial -> Type
NoLiteralSuccess ne ke reached = (other : Nat) -> (candidate : TrialSuccess ne ke (checkedTape reached) other) ->
  (0 readback : runInput ne ke (requestAt reached other) = successAsResult (checkedTape reached) candidate) -> Void

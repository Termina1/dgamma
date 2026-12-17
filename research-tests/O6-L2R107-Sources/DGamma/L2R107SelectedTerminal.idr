module DGamma.L2R107SelectedTerminal

import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R106UnslottedInput
import DGamma.L2R107SelectedStep

%default total
%unbound_implicits off

||| There is no outgoing selected step, at any ordinal or successor.
public export
0 SelectedTerminal : (ne : DecEq Nat) -> (ke : DecEq Bool) ->
  {0 initialName : DecEq Nat} -> {0 initialKey : DecEq Bool} ->
  {0 initial : SystemState Nat Bool (\_ => Unit) Unit String} ->
  UnslottedInput initialName initialKey initial -> Type
SelectedTerminal ne ke source = {0 ordinal : Nat} -> {0 next : UnslottedInput initialName initialKey initial} ->
  (0 move : SelectedStep ne ke source ordinal next) -> Void

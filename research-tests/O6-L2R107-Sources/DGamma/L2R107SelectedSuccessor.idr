module DGamma.L2R107SelectedSuccessor

import Data.DPair
import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R106UnslottedInput
import DGamma.L2R107SelectedStep

%default total
%unbound_implicits off

||| Forget the edge label existentially. Accessible uses successor-first
||| orientation, so induction follows the forward execution direction.
public export
0 SelectedSuccessor : (ne : DecEq Nat) -> (ke : DecEq Bool) ->
  {0 initialName : DecEq Nat} -> {0 initialKey : DecEq Bool} ->
  {0 initial : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (next, source : UnslottedInput initialName initialKey initial) -> Type
SelectedSuccessor ne ke next source = Exists {type = Nat} (\ordinal => SelectedStep ne ke source ordinal next)

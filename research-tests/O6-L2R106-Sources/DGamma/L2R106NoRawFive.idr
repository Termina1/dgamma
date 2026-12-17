module DGamma.L2R106NoRawFive

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3

%default total
%unbound_implicits off

||| Excludes births at all coordinates, for either parent form and every payload.
public export
0 NoRawFive : {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} -> Transitions a z -> Type
NoRawFive tape = (parent : Parent Nat) -> (payload : Component Bool (\_ => Unit) Unit String) ->
  LocatedActionOccurrence (OInsert 5 parent payload) tape -> Void

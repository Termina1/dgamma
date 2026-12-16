module DGamma.L2R106RawFiveAction

import DGamma.Calculus

%default total
%unbound_implicits off

||| Purely historical raw-name test. In particular, this does not assert
||| ChildOf 2, the empty payload, or current presence in the registry.
public export
data RawFiveAction : Action Nat Bool (\_ => Unit) Unit String -> Type where
  InsertsFive : {parent : Parent Nat} -> {component : Component Bool (\_ => Unit) Unit String} ->
    RawFiveAction (OInsert 5 parent component)

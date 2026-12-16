module DGamma.L2R106DecideFiveAction

import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R106RawFiveAction

%default total
%unbound_implicits off

||| Inspect the stored action, never a checked evaluator or registry row.
export
decideFiveAction : (action : Action Nat Bool (\_ => Unit) Unit String) -> Dec (RawFiveAction action)
decideFiveAction (OInsert n parent component) = case decEq @{the (DecEq Nat) %search} n 5 of
  Yes Refl => Yes InsertsFive
  No different => No (\isFive => case isFive of InsertsFive => different Refl)
decideFiveAction (ORetire n) = No (\isFive => case isFive of InsertsFive impossible)
decideFiveAction (ORemove n) = No (\isFive => case isFive of InsertsFive impossible)
decideFiveAction (LBegin n) = No (\isFive => case isFive of InsertsFive impossible)
decideFiveAction (LAdvance n) = No (\isFive => case isFive of InsertsFive impossible)
decideFiveAction (LDivert n) = No (\isFive => case isFive of InsertsFive impossible)
decideFiveAction (LLeave n) = No (\isFive => case isFive of InsertsFive impossible)
decideFiveAction (LUnload n) = No (\isFive => case isFive of InsertsFive impossible)

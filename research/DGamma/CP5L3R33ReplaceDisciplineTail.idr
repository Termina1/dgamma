module DGamma.CP5L3R33ReplaceDisciplineTail

import DGamma.Calculus
import DGamma.CP3
import Decidable.Equality

%default total
%unbound_implicits off

||| Rebuild a discipline across the identical checked prefix. Root ranks
||| and actual child yield are stable because the source cells are identical.
||| The right inverse-provenance field is newly derived from right safety;
||| neither alternative of the old inverse-provenance field is transported.
public export
0 l3r33ReplaceDisciplineTail : {first, cut, endL, endR : SystemState Nat Void (const Unit) Unit Void} ->
  {nameEq : DecEq Nat} -> {protocol : RegistrationProtocol Void (const Unit) Unit Void} ->
  (prior : Transitions first cut) -> (oldTail : Transitions cut endL) -> (newTail : Transitions cut endR) ->
  RegistrationDiscipline protocol nameEq (appendTransitions prior oldTail) ->
  ((parent : Nat) -> NoParentRecovery parent (appendTransitions prior newTail)) ->
  RegistrationDiscipline protocol nameEq newTail -> RegistrationDiscipline protocol nameEq (appendTransitions prior newTail)
l3r33ReplaceDisciplineTail NoTransitions _ _ _ _ final = final
l3r33ReplaceDisciplineTail {protocol} {nameEq} {first} {endR} (MoreTransitions {middle} step@(Fired _ _ action _ _) rest)
  oldTail newTail (RegistrationDisciplineStep _ _ oldHere oldLater) safe final =
    RegistrationDisciplineStep step (appendTransitions rest newTail) (renew action oldHere)
      (l3r33ReplaceDisciplineTail rest oldTail newTail oldLater nextSafe final)
  where
    0 nextSafe : (parent : Nat) -> NoParentRecovery parent (appendTransitions rest newTail)
    nextSafe parent = case safe parent of
      NoParentRecoveryStep _ _ _ later => later

    0 renew : (op : Action Nat Void (const Unit) Unit Void) ->
      RegistrationStepDiscipline protocol nameEq op first (appendTransitions rest oldTail) ->
      RegistrationStepDiscipline protocol nameEq op first (appendTransitions rest newTail)
    renew (OInsert _ Root _) rank = rank
    renew (OInsert _ (ChildOf parent) _) (actualYield, _) = (actualYield, ParentDoesNotRecover (nextSafe parent))
    renew (ORetire _) _ = ()
    renew (ORemove _) _ = ()
    renew (LBegin _) _ = ()
    renew (LAdvance _) _ = ()
    renew (LDivert _) _ = ()
    renew (LLeave _) _ = ()
    renew (LUnload _) _ = ()

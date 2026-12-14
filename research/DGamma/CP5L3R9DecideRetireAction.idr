module DGamma.CP5L3R9DecideRetireAction

import DGamma.Calculus
import DGamma.Coeffects
import Decidable.Equality

%default total
%unbound_implicits off

||| Inspect just the retirement constructor; arbitrary inserted components
||| need no equality dictionary.
export
l3r9DecideRetireAction :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (selected : name) ->
  (action : Action name key value world error) -> Dec (action = ORetire selected)
l3r9DecideRetireAction nameEq selected (ORetire owner) =
  case decEq @{nameEq} owner selected of
    Yes same => Yes (cong ORetire same)
    No different => No (\same => different (case same of Refl => Refl))
l3r9DecideRetireAction _ _ (OInsert _ _ _) = No (\same => case same of Refl impossible)
l3r9DecideRetireAction _ _ (ORemove _) = No (\same => case same of Refl impossible)
l3r9DecideRetireAction _ _ (LBegin _) = No (\same => case same of Refl impossible)
l3r9DecideRetireAction _ _ (LAdvance _) = No (\same => case same of Refl impossible)
l3r9DecideRetireAction _ _ (LDivert _) = No (\same => case same of Refl impossible)
l3r9DecideRetireAction _ _ (LLeave _) = No (\same => case same of Refl impossible)
l3r9DecideRetireAction _ _ (LUnload _) = No (\same => case same of Refl impossible)

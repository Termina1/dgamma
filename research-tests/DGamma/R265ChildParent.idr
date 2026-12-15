module DGamma.R265ChildParent

import DGamma.Calculus
import Decidable.Equality

%default total
%unbound_implicits off

||| Decide the exact ChildOf owner guard with the actual name decision.
public export
r265ChildParent : {name : Type} -> (nameEq : DecEq name) ->
  (observed : Parent name) -> (owner : name) -> Dec (observed = ChildOf owner)
r265ChildParent nameEq Root owner = No (\same => case same of Refl impossible)
r265ChildParent {name} nameEq (ChildOf recorded) owner = case decEq @{nameEq} recorded owner of
  Yes same => Yes (cong ChildOf same)
  No different => No (\same => different (injectChild recorded owner same))
  where
    injectChild : (left, right : name) -> ChildOf left = ChildOf right -> left = right
    injectChild _ _ Refl = Refl

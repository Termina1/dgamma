module DGamma.L2R69LifecycleOwnerRole

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.L2R69OwnerActionRole

%default total
%unbound_implicits off

||| Only a genuine lifecycle label can witness the right-hand role;
||| neither a root's orchestration controls nor a child's controls do.
export
0 lifecycleOwnerRole : {name, key, world, error : Type} -> {value : key -> Type} ->
  (action : Action name key value world error) ->
  (0 active : isLifecycleAction action = True) -> ownerActionRole action = Just (Right (actionOwner action))
lifecycleOwnerRole (OInsert _ _ _) Refl impossible
lifecycleOwnerRole (ORetire _) Refl impossible
lifecycleOwnerRole (ORemove _) Refl impossible
lifecycleOwnerRole (LBegin _) _ = Refl
lifecycleOwnerRole (LAdvance _) _ = Refl
lifecycleOwnerRole (LDivert _) _ = Refl
lifecycleOwnerRole (LLeave _) _ = Refl
lifecycleOwnerRole (LUnload _) _ = Refl

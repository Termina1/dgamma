module DGamma.L2R69OwnerActionRole

import DGamma.Calculus

%default total
%unbound_implicits off

||| Position-preserving projection for the own-lifecycle ordering
||| clause only. Left denotes a root birth; Right denotes lifecycle.
||| ChildOf births and orchestration controls retain a Nothing slot.
public export
ownerActionRole : {name, key, world, error : Type} -> {value : key -> Type} ->
  Action name key value world error -> Maybe (Either name name)
ownerActionRole (OInsert actor Root _) = Just (Left actor)
ownerActionRole (OInsert _ (ChildOf _) _) = Nothing
ownerActionRole (ORetire _) = Nothing
ownerActionRole (ORemove _) = Nothing
ownerActionRole (LBegin actor) = Just (Right actor)
ownerActionRole (LAdvance actor) = Just (Right actor)
ownerActionRole (LDivert actor) = Just (Right actor)
ownerActionRole (LLeave actor) = Just (Right actor)
ownerActionRole (LUnload actor) = Just (Right actor)

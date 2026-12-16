module DGamma.L2R108DecChosenAction

import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R93PacketSlot
import DGamma.L2R108ChosenAction

%default total
%unbound_implicits off

||| Read the supplied edge's name decisions; no comparison of components.
export
decChosenAction : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (owner, child : name) -> (slot : PacketSlot) ->
  (op : Action name key value world error) -> Dec (ChosenAction owner child slot op)
decChosenAction _ _ _ ChildBirth (OInsert _ Root _) = No (\seen => case seen of _ impossible)
decChosenAction ne owner child ChildBirth (OInsert actor (ChildOf parent) _) =
  case decEq @{ne} actor child of
    No different => No (\ChosenBirth => different Refl)
    Yes Refl => case decEq @{ne} parent owner of
      No different => No (\ChosenBirth => different Refl)
      Yes Refl => Yes ChosenBirth
decChosenAction _ _ _ ChildBirth (ORetire _) = No (\seen => case seen of _ impossible)
decChosenAction _ _ _ ChildBirth (ORemove _) = No (\seen => case seen of _ impossible)
decChosenAction _ _ _ ChildBirth (LBegin _) = No (\seen => case seen of _ impossible)
decChosenAction _ _ _ ChildBirth (LAdvance _) = No (\seen => case seen of _ impossible)
decChosenAction _ _ _ ChildBirth (LDivert _) = No (\seen => case seen of _ impossible)
decChosenAction _ _ _ ChildBirth (LLeave _) = No (\seen => case seen of _ impossible)
decChosenAction _ _ _ ChildBirth (LUnload _) = No (\seen => case seen of _ impossible)
decChosenAction _ _ _ OwnerBegin (OInsert _ Root _) = No (\seen => case seen of _ impossible)
decChosenAction _ _ _ OwnerBegin (OInsert _ (ChildOf _) _) = No (\seen => case seen of _ impossible)
decChosenAction _ _ _ OwnerBegin (ORetire _) = No (\seen => case seen of _ impossible)
decChosenAction _ _ _ OwnerBegin (ORemove _) = No (\seen => case seen of _ impossible)
decChosenAction ne owner child OwnerBegin (LBegin actor) =
  case decEq @{ne} actor owner of
    No different => No (\ChosenBegin => different Refl)
    Yes Refl => Yes ChosenBegin
decChosenAction _ _ _ OwnerBegin (LAdvance _) = No (\seen => case seen of _ impossible)
decChosenAction _ _ _ OwnerBegin (LDivert _) = No (\seen => case seen of _ impossible)
decChosenAction _ _ _ OwnerBegin (LLeave _) = No (\seen => case seen of _ impossible)
decChosenAction _ _ _ OwnerBegin (LUnload _) = No (\seen => case seen of _ impossible)
decChosenAction _ _ _ OwnerFinish (OInsert _ Root _) = No (\seen => case seen of _ impossible)
decChosenAction _ _ _ OwnerFinish (OInsert _ (ChildOf _) _) = No (\seen => case seen of _ impossible)
decChosenAction _ _ _ OwnerFinish (ORetire _) = No (\seen => case seen of _ impossible)
decChosenAction _ _ _ OwnerFinish (ORemove _) = No (\seen => case seen of _ impossible)
decChosenAction _ _ _ OwnerFinish (LBegin _) = No (\seen => case seen of _ impossible)
decChosenAction ne owner child OwnerFinish (LAdvance actor) =
  case decEq @{ne} actor owner of
    No different => No (\ChosenFinish => different Refl)
    Yes Refl => Yes ChosenFinish
decChosenAction _ _ _ OwnerFinish (LDivert _) = No (\seen => case seen of _ impossible)
decChosenAction _ _ _ OwnerFinish (LLeave _) = No (\seen => case seen of _ impossible)
decChosenAction _ _ _ OwnerFinish (LUnload _) = No (\seen => case seen of _ impossible)
decChosenAction _ _ _ ChildRetire (OInsert _ Root _) = No (\seen => case seen of _ impossible)
decChosenAction _ _ _ ChildRetire (OInsert _ (ChildOf _) _) = No (\seen => case seen of _ impossible)
decChosenAction ne owner child ChildRetire (ORetire actor) =
  case decEq @{ne} actor child of
    No different => No (\ChosenRetire => different Refl)
    Yes Refl => Yes ChosenRetire
decChosenAction _ _ _ ChildRetire (ORemove _) = No (\seen => case seen of _ impossible)
decChosenAction _ _ _ ChildRetire (LBegin _) = No (\seen => case seen of _ impossible)
decChosenAction _ _ _ ChildRetire (LAdvance _) = No (\seen => case seen of _ impossible)
decChosenAction _ _ _ ChildRetire (LDivert _) = No (\seen => case seen of _ impossible)
decChosenAction _ _ _ ChildRetire (LLeave _) = No (\seen => case seen of _ impossible)
decChosenAction _ _ _ ChildRetire (LUnload _) = No (\seen => case seen of _ impossible)
decChosenAction _ _ _ ChildRemove (OInsert _ Root _) = No (\seen => case seen of _ impossible)
decChosenAction _ _ _ ChildRemove (OInsert _ (ChildOf _) _) = No (\seen => case seen of _ impossible)
decChosenAction _ _ _ ChildRemove (ORetire _) = No (\seen => case seen of _ impossible)
decChosenAction ne owner child ChildRemove (ORemove actor) =
  case decEq @{ne} actor child of
    No different => No (\ChosenRemove => different Refl)
    Yes Refl => Yes ChosenRemove
decChosenAction _ _ _ ChildRemove (LBegin _) = No (\seen => case seen of _ impossible)
decChosenAction _ _ _ ChildRemove (LAdvance _) = No (\seen => case seen of _ impossible)
decChosenAction _ _ _ ChildRemove (LDivert _) = No (\seen => case seen of _ impossible)
decChosenAction _ _ _ ChildRemove (LLeave _) = No (\seen => case seen of _ impossible)
decChosenAction _ _ _ ChildRemove (LUnload _) = No (\seen => case seen of _ impossible)

module DGamma.L2R93DecPacketActionForm

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R10OrdinalData
import DGamma.L2R93PacketSlot
import DGamma.L2R93PacketActionForm

%default total
%unbound_implicits off

||| Match only the action constructor and Nat owners; the child payload is separate.
export
decPacketActionForm : (slot : PacketSlot) -> (action : Action Nat Bool (\_ => Unit) Unit String) ->
  Dec (PacketActionForm slot action)
decPacketActionForm ChildBirth (OInsert _ Root _) = No (\seen => case seen of _ impossible)
decPacketActionForm ChildBirth (OInsert actor (ChildOf parent) _) =
  case decEq @{fst fixtureDictionaries} actor 5 of
    No other => No (\ChildForm => other Refl)
    Yes Refl => case decEq @{fst fixtureDictionaries} parent 2 of
      No other => No (\ChildForm => other Refl)
      Yes Refl => Yes ChildForm
decPacketActionForm ChildBirth (ORetire _) = No (\seen => case seen of _ impossible)
decPacketActionForm ChildBirth (ORemove _) = No (\seen => case seen of _ impossible)
decPacketActionForm ChildBirth (LBegin _) = No (\seen => case seen of _ impossible)
decPacketActionForm ChildBirth (LAdvance _) = No (\seen => case seen of _ impossible)
decPacketActionForm ChildBirth (LDivert _) = No (\seen => case seen of _ impossible)
decPacketActionForm ChildBirth (LLeave _) = No (\seen => case seen of _ impossible)
decPacketActionForm ChildBirth (LUnload _) = No (\seen => case seen of _ impossible)
decPacketActionForm OwnerBegin (OInsert _ _ _) = No (\seen => case seen of _ impossible)
decPacketActionForm OwnerBegin (ORetire _) = No (\seen => case seen of _ impossible)
decPacketActionForm OwnerBegin (ORemove _) = No (\seen => case seen of _ impossible)
decPacketActionForm OwnerBegin (LBegin actor) =
  case decEq @{fst fixtureDictionaries} actor 2 of
    No other => No (\BeginForm => other Refl)
    Yes Refl => Yes BeginForm
decPacketActionForm OwnerBegin (LAdvance _) = No (\seen => case seen of _ impossible)
decPacketActionForm OwnerBegin (LDivert _) = No (\seen => case seen of _ impossible)
decPacketActionForm OwnerBegin (LLeave _) = No (\seen => case seen of _ impossible)
decPacketActionForm OwnerBegin (LUnload _) = No (\seen => case seen of _ impossible)
decPacketActionForm OwnerFinish (OInsert _ _ _) = No (\seen => case seen of _ impossible)
decPacketActionForm OwnerFinish (ORetire _) = No (\seen => case seen of _ impossible)
decPacketActionForm OwnerFinish (ORemove _) = No (\seen => case seen of _ impossible)
decPacketActionForm OwnerFinish (LBegin _) = No (\seen => case seen of _ impossible)
decPacketActionForm OwnerFinish (LAdvance actor) =
  case decEq @{fst fixtureDictionaries} actor 2 of
    No other => No (\FinishForm => other Refl)
    Yes Refl => Yes FinishForm
decPacketActionForm OwnerFinish (LDivert _) = No (\seen => case seen of _ impossible)
decPacketActionForm OwnerFinish (LLeave _) = No (\seen => case seen of _ impossible)
decPacketActionForm OwnerFinish (LUnload _) = No (\seen => case seen of _ impossible)
decPacketActionForm ChildRetire (OInsert _ _ _) = No (\seen => case seen of _ impossible)
decPacketActionForm ChildRetire (ORetire actor) =
  case decEq @{fst fixtureDictionaries} actor 5 of
    No other => No (\RetireForm => other Refl)
    Yes Refl => Yes RetireForm
decPacketActionForm ChildRetire (ORemove _) = No (\seen => case seen of _ impossible)
decPacketActionForm ChildRetire (LBegin _) = No (\seen => case seen of _ impossible)
decPacketActionForm ChildRetire (LAdvance _) = No (\seen => case seen of _ impossible)
decPacketActionForm ChildRetire (LDivert _) = No (\seen => case seen of _ impossible)
decPacketActionForm ChildRetire (LLeave _) = No (\seen => case seen of _ impossible)
decPacketActionForm ChildRetire (LUnload _) = No (\seen => case seen of _ impossible)
decPacketActionForm ChildRemove (OInsert _ _ _) = No (\seen => case seen of _ impossible)
decPacketActionForm ChildRemove (ORetire _) = No (\seen => case seen of _ impossible)
decPacketActionForm ChildRemove (ORemove actor) =
  case decEq @{fst fixtureDictionaries} actor 5 of
    No other => No (\RemoveForm => other Refl)
    Yes Refl => Yes RemoveForm
decPacketActionForm ChildRemove (LBegin _) = No (\seen => case seen of _ impossible)
decPacketActionForm ChildRemove (LAdvance _) = No (\seen => case seen of _ impossible)
decPacketActionForm ChildRemove (LDivert _) = No (\seen => case seen of _ impossible)
decPacketActionForm ChildRemove (LLeave _) = No (\seen => case seen of _ impossible)
decPacketActionForm ChildRemove (LUnload _) = No (\seen => case seen of _ impossible)

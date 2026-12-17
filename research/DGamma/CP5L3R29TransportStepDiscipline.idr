module DGamma.CP5L3R29TransportStepDiscipline

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R29SyncTrace
import DGamma.CP5L3R29TransportRetirement
import Decidable.Equality

%default total
%unbound_implicits off

||| Yield data moves along the actual source-state equality; the child's
||| inverse provenance follows the paired post-insert tapes instead.
public export
0 l3r29TransportStepDiscipline :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {oldBefore, newBefore, oldStart, oldEnd, newStart, newEnd :
    SystemState name key value world error} ->
  {old : Transitions oldStart oldEnd} -> {new : Transitions newStart newEnd} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) ->
  (op : Action name key value world error) -> oldBefore = newBefore ->
  L3R29SyncTrace old new -> RegistrationStepDiscipline protocol nameEq op oldBefore old ->
  RegistrationStepDiscipline protocol nameEq op newBefore new
l3r29TransportStepDiscipline _ _ (OInsert _ Root _) _ _ rank = rank
l3r29TransportStepDiscipline _ _ (OInsert _ (ChildOf _) _) Refl sync (nativeYield, retires) =
  (nativeYield, l3r29TransportRetirement sync retires)
l3r29TransportStepDiscipline _ _ (ORetire _) _ _ _ = ()
l3r29TransportStepDiscipline _ _ (ORemove _) _ _ _ = ()
l3r29TransportStepDiscipline _ _ (LBegin _) _ _ _ = ()
l3r29TransportStepDiscipline _ _ (LAdvance _) _ _ _ = ()
l3r29TransportStepDiscipline _ _ (LDivert _) _ _ _ = ()
l3r29TransportStepDiscipline _ _ (LLeave _) _ _ _ = ()
l3r29TransportStepDiscipline _ _ (LUnload _) _ _ _ = ()

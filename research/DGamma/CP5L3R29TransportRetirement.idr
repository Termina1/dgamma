module DGamma.CP5L3R29TransportRetirement

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R29SyncTrace
import DGamma.CP5L3R29TransportNoRecovery
import DGamma.CP5L3R29TransportRetiresBefore

%default total
%unbound_implicits off

||| Both alternatives of CP3's inverse-registration witness are preserved
||| across corresponding native action/tag heads and an extra Remove tail.
public export
0 l3r29TransportRetirement :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {oldStart, oldEnd, newStart, newEnd : SystemState name key value world error} ->
  {old : Transitions oldStart oldEnd} -> {new : Transitions newStart newEnd} ->
  {parent, child : name} ->
  L3R29SyncTrace old new -> ChildRetirementProvenance parent child old ->
  ChildRetirementProvenance parent child new
l3r29TransportRetirement sync (ParentDoesNotRecover absent) =
  ParentDoesNotRecover (l3r29TransportNoRecovery sync absent)
l3r29TransportRetirement sync (ChildRetiredBeforeParent retires) =
  ChildRetiredBeforeParent (l3r29TransportRetiresBefore sync retires)

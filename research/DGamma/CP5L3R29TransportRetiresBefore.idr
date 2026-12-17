module DGamma.CP5L3R29TransportRetiresBefore

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R29ReflectRecovery
import DGamma.CP5L3R29SyncTrace

%default total
%unbound_implicits off

public export
0 l3r29TransportRetiresBefore :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {oldStart, oldEnd, newStart, newEnd : SystemState name key value world error} ->
  {old : Transitions oldStart oldEnd} -> {new : Transitions newStart newEnd} ->
  {parent, child : name} ->
  L3R29SyncTrace old new -> ChildRetiresBeforeRecovery parent child old ->
  ChildRetiresBeforeRecovery parent child new
l3r29TransportRetiresBefore (L3R29SyncNext _ newEdge _ newTail action _ _)
  (ChildRetiresNow _ _ retires) = ChildRetiresNow newEdge newTail (trans (sym action) retires)
l3r29TransportRetiresBefore (L3R29SyncNext oldEdge newEdge _ newTail action tag more)
  (ChildRetiresLater _ _ notHere later) =
    ChildRetiresLater newEdge newTail
      (\recovery => notHere (l3r29ReflectRecovery {old = oldEdge} {new = newEdge} action tag recovery))
      (l3r29TransportRetiresBefore more later)

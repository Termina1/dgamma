module DGamma.CP5L3R29TransportNoRecovery

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R29ReflectRecovery
import DGamma.CP5L3R29RemoveTailNoRecovery
import DGamma.CP5L3R29SyncTrace

%default total
%unbound_implicits off

public export
0 l3r29TransportNoRecovery :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {oldStart, oldEnd, newStart, newEnd : SystemState name key value world error} ->
  {old : Transitions oldStart oldEnd} -> {new : Transitions newStart newEnd} ->
  {parent : name} ->
  L3R29SyncTrace old new -> NoParentRecovery parent old -> NoParentRecovery parent new
l3r29TransportNoRecovery (L3R29SyncEnd extra) NoParentRecoveryEnd =
  l3r29RemoveTailNoRecovery extra
l3r29TransportNoRecovery (L3R29SyncNext oldEdge newEdge _ newTail action tag more)
  (NoParentRecoveryStep _ _ notHere later) =
    NoParentRecoveryStep newEdge newTail
      (\recovery => notHere (l3r29ReflectRecovery {old = oldEdge} {new = newEdge} action tag recovery))
      (l3r29TransportNoRecovery more later)

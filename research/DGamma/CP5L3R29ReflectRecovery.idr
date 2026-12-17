module DGamma.CP5L3R29ReflectRecovery

import DGamma.Calculus
import DGamma.CP3

%default total
%unbound_implicits off

||| Recovery observes only the native action and tag. Reflect it from the
||| new head to the old head without identifying their transition values.
public export
0 l3r29ReflectRecovery :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {oldStart, oldMid, newStart, newMid : SystemState name key value world error} ->
  {old : Transition oldStart oldMid} -> {new : Transition newStart newMid} ->
  {parent : name} ->
  transitionAction old = transitionAction new -> transitionTag old = transitionTag new ->
  ParentRecoveryStep parent new -> ParentRecoveryStep parent old
l3r29ReflectRecovery action _ (ParentLeaves edge) = ParentLeaves (trans action edge)
l3r29ReflectRecovery action _ (ParentDivertsBefore edge) = ParentDivertsBefore (trans action edge)
l3r29ReflectRecovery action tag (ParentDivertsAfter edge rule) =
  ParentDivertsAfter (trans action edge) (trans tag rule)
l3r29ReflectRecovery action tag (ParentRaises edge rule) =
  ParentRaises (trans action edge) (trans tag rule)

module DGamma.CP5L3R29RemoveNotRecovery

import DGamma.Calculus
import DGamma.CP3

%default total
%unbound_implicits off

||| O-Remove is none of the four CP3 parent recovery events, even when
||| the removed key is the parent itself.
public export
0 l3r29RemoveNotRecovery :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {before, afterState : SystemState name key value world error} ->
  {edge : Transition before afterState} -> {parent, removed : name} ->
  transitionAction edge = ORemove removed -> ParentRecoveryStep parent edge -> Void
l3r29RemoveNotRecovery removes (ParentLeaves leaves) =
  case trans (sym removes) leaves of Refl impossible
l3r29RemoveNotRecovery removes (ParentDivertsBefore diverts) =
  case trans (sym removes) diverts of Refl impossible
l3r29RemoveNotRecovery removes (ParentDivertsAfter advances _) =
  case trans (sym removes) advances of Refl impossible
l3r29RemoveNotRecovery removes (ParentRaises advances _) =
  case trans (sym removes) advances of Refl impossible

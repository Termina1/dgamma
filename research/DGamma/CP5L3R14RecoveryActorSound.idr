module DGamma.CP5L3R14RecoveryActorSound

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R14RecoveryActor

%default total
%unbound_implicits off

public export
0 l3r14RecoveryActorSound : {name, key, world, error : Type} -> {value : key -> Type} ->
  {before, afterState : SystemState name key value world error} ->
  {parent : name} -> (edge : Transition before afterState) -> ParentRecoveryStep parent edge ->
  l3r14RecoveryActor (transitionAction edge) (transitionTag edge) = Just parent
l3r14RecoveryActorSound edge (ParentLeaves acts) = rewrite acts in Refl
l3r14RecoveryActorSound edge (ParentDivertsBefore acts) = rewrite acts in Refl
l3r14RecoveryActorSound edge (ParentDivertsAfter acts tag) = rewrite acts in rewrite tag in Refl
l3r14RecoveryActorSound edge (ParentRaises acts tag) = rewrite acts in rewrite tag in Refl

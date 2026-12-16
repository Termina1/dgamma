module DGamma.R279CoreLifecycleOwner

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R264CoreGrammarTail

%default total
%unbound_implicits off

||| A lifecycle hit in the native core has the owner of the actual core
||| constructor at that occurrence. The other core constructors are not life.
public export
0 r279CoreLifecycleOwner :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {owner : name} ->
  {first, before, afterState, last : SystemState name key value world error} ->
  {core : Transitions first last} -> {edge : Transition before afterState} ->
  ActorLifecycleCore nameEq owner core -> OccursIn edge core ->
  isLifecycleAction (transitionAction edge) = True -> transitionActor edge = owner
r279CoreLifecycleOwner (CoreLifecycleStep _ _ _ owned _) OccursHere _ = owned
r279CoreLifecycleOwner (CoreYieldedRegistrationStep _ _ inserted _) OccursHere life =
  void (uninhabited (trans (sym (cong isLifecycleAction inserted)) life))
r279CoreLifecycleOwner (CoreChildRetireStep _ _ _ _ _ _ retired _) OccursHere life =
  void (uninhabited (trans (sym (cong isLifecycleAction retired)) life))
r279CoreLifecycleOwner (CoreChildRemoveStep _ _ _ _ _ _ removed _) OccursHere life =
  void (uninhabited (trans (sym (cong isLifecycleAction removed)) life))
r279CoreLifecycleOwner grammar (OccursLater there) life =
  r279CoreLifecycleOwner (r264CoreGrammarTail grammar) there life

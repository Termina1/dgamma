module DGamma.R272ClearExcludesLife

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19AdjacentReplayProducerSpike
import DGamma.CP5O19PhysicalOriginSpike

%default total
%unbound_implicits off

||| Use a native occurrence path to contradict the exterior clearance
||| proof, without substituting a same-label occurrence from elsewhere.
public export
0 r272ClearExcludesLife : {name, key, world, error : Type} -> {value : key -> Type} ->
  {owner : name} -> {first, end : SystemState name key value world error} -> {tape : Transitions first end} ->
  NoLifecycleBy owner tape -> {request : Action name key value world error} ->
  LocatedActionOccurrence request tape -> isLifecycleAction request = True -> actionOwner request = owner -> Void
r272ClearExcludesLife {owner} clear hit life owned =
  reject clear (o19LocatedMember hit) (trans (cong isLifecycleAction (locatedAction hit)) life)
    (trans (o19TransitionActorOwner (locatedTransition hit)) (trans (cong actionOwner (locatedAction hit)) owned))
  where
    0 reject : {start, last, pre, post : SystemState name key value world error} ->
      {segment : Transitions start last} -> {edge : Transition pre post} -> NoLifecycleBy owner segment -> OccursIn edge segment ->
      isLifecycleAction (transitionAction edge) = True -> transitionActor edge = owner -> Void
    reject NoLifecycleByEnd member _ _ = noOccurrenceInEmpty member
    reject (NoLifecycleByStep _ _ no _) OccursHere onActor same = no onActor same
    reject (NoLifecycleByStep _ _ _ later) (OccursLater there) onActor same = reject later there onActor same

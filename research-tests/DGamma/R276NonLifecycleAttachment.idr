module DGamma.R276NonLifecycleAttachment

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19AttachedPairsSpike
import DGamma.CP5O19SurfaceSpike

%default total
%unbound_implicits off

||| Inspect an actual block member already proved not to be the owner's
||| lifecycle. It cannot be the opening. The reached block's own grammar
||| supplies its child or bundled-root witness at that exact occurrence.
public export
0 r276NonLifecycleAttachment : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> {keyEq : DecEq key} -> {owner : name} ->
  {initial, final, before, after : SystemState name key value world error} -> {tape : Transitions initial final} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner tape) ->
  (edge : Transition before after) -> OccursIn edge (actorBlockTrace block) ->
  Not (isLifecycleAction (transitionAction edge) = True, transitionActor edge = owner) ->
  (isLifecycleAction (transitionAction edge) = False,
    (coreEnd : SystemState name key value world error ** core : Transitions (blockStart block) coreEnd **
      O19AttachedEdge name key world error value nameEq owner core edge))
r276NonLifecycleAttachment nameEq block _ OccursHere excluded = void (excluded (Refl, Refl))
r276NonLifecycleAttachment {owner} nameEq block edge (OccursLater member) excluded =
  case o19AttachedBodyOccurrence edge (o19ObserveAttachedBody nameEq owner (blockBody block) (blockActorOnly block)) member of
    (end ** core ** shape) => (nonLife shape, (end ** core ** shape))
  where
    0 nonLife : {end : SystemState name key value world error} -> {core : Transitions (blockStart block) end} ->
      O19AttachedEdge name key world error value nameEq owner core edge -> isLifecycleAction (transitionAction edge) = False
    nonLife (AttachedLifecycle life belongs) = void (excluded (life, belongs))
    nonLife (AttachedChildInsert _ _ action) = cong isLifecycleAction action
    nonLife (AttachedChildRetire _ _ _ _ action) = cong isLifecycleAction action
    nonLife (AttachedChildRemove _ _ _ _ action) = cong isLifecycleAction action
    nonLife (AttachedRootInsert _ _ _ action _) = cong isLifecycleAction action
    nonLife (AttachedRootRetire _ _ _ _ _ _ action) = cong isLifecycleAction action
    nonLife (AttachedRootRemove _ _ _ _ _ _ action) = cong isLifecycleAction action

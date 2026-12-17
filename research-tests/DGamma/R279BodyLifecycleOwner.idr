module DGamma.R279BodyLifecycleOwner

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R247BundleHasNoLifecycle
import DGamma.R277SourceRightCut
import DGamma.R278PartitionOccurrence
import DGamma.R279CoreLifecycleOwner

%default total
%unbound_implicits off

||| Native ordered-bundle orchestration rules out the tail at the exact
||| lifecycle occurrence. The residual core position determines the owner.
public export
0 r279BodyLifecycleOwner :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {first, before, afterState, last : SystemState name key value world error} -> {source : Transitions first last} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner source) ->
  (edge : Transition before afterState) -> OccursIn edge (blockBody block) ->
  isLifecycleAction (transitionAction edge) = True -> transitionActor edge = owner
r279BodyLifecycleOwner block edge member life =
  case r277SourceRightCut block of
    (_ ** core ** tail ** (bodyExact, grammar, ordered)) =>
      case r278PartitionOccurrence core tail edge (replace {p = OccursIn edge} (sym bodyExact) member) of
        Left here => r279CoreLifecycleOwner grammar here life
        Right there => void (uninhabited (trans (sym (r247BundleHasNoLifecycle ordered there)) life))

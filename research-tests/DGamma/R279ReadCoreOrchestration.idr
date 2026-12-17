module DGamma.R279ReadCoreOrchestration

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R264CoreCell
import DGamma.R264ReadCoreOccurrence
import DGamma.R279CoreOrchestrationCell

%default total
%unbound_implicits off

||| Read the checked native row at this immediate pre-state. Ruling out
||| lifecycle leaves only the two actual orchestration branches of the core.
public export
0 r279ReadCoreOrchestration :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner : name) ->
  {first, before, afterState, last : SystemState name key value world error} ->
  {core : Transitions first last} -> {edge : Transition before afterState} ->
  AlignedTransitions name key world error value nameEq keyEq core ->
  ActorLifecycleCore nameEq owner core -> OccursIn edge core ->
  isLifecycleAction (transitionAction edge) = False -> R279CoreOrchestrationCell nameEq keyEq owner edge
r279ReadCoreOrchestration nameEq keyEq owner aligned grammar member nonLife =
  case r264ReadCoreOccurrence nameEq keyEq owner aligned grammar member of
    R264CoreLife life _ => void (uninhabited (trans (sym nonLife) life))
    R264CoreChildRegistration child component row => R279CoreChildBirth child component row
    R264CoreChildControl child control row => R279CoreChildControl child control row

module DGamma.R264ReadCoreHead

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R264CoreCell
import DGamma.R264ReadControlHead
import DGamma.R264ReadRegistrationHead
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the role and checked row of a physical core head through its
||| genuine core grammar. Retire and Remove call different R247 phases.
public export
0 r264ReadCoreHead : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner : name) ->
  {before, next, final : SystemState name key value world error} ->
  {edge : Transition before next} -> {rest : Transitions next final} ->
  AlignedTransitions name key world error value nameEq keyEq (MoreTransitions edge rest) ->
  ActorLifecycleCore nameEq owner (MoreTransitions edge rest) -> R264CoreCell nameEq keyEq owner edge
r264ReadCoreHead nameEq keyEq owner aligned (CoreLifecycleStep _ _ life owned _) = R264CoreLife life owned
r264ReadCoreHead nameEq keyEq owner aligned (CoreYieldedRegistrationStep {child} {component} step rest exact _) =
  R264CoreChildRegistration child component
    (r264ReadRegistrationHead nameEq keyEq child (ChildOf owner) component step rest aligned exact)
r264ReadCoreHead nameEq keyEq owner aligned (CoreChildRetireStep step rest child row found parent exact _) =
  R264CoreChildControl child LocalRetire
    (r264ReadControlHead nameEq keyEq step rest aligned child LocalRetire exact row found parent)
r264ReadCoreHead nameEq keyEq owner aligned (CoreChildRemoveStep step rest child row found parent exact _) =
  R264CoreChildControl child LocalRemove
    (r264ReadControlHead nameEq keyEq step rest aligned child LocalRemove exact row found parent)

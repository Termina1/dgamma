module DGamma.R274CoreRootAtMember

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R274CoreHeadForeignToRoot

%default total
%unbound_implicits off

||| Follow the original pending Root's exact row up to the witnessed
||| pre-edge cut of an arbitrary native occurrence in the original core.
public export
0 r274CoreRootAtMember : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {root, owner : name} ->
  {start, end, before, afterState : SystemState name key value world error} ->
  {core : Transitions start end} -> {edge : Transition before afterState} ->
  AlignedTransitions name key world error value nameEq keyEq core -> ActorLifecycleCore nameEq owner core ->
  Not (root = owner) -> (row : Fiber name key value world error) -> fiberParent row = Root ->
  lookupFiber @{nameEq} root (registry start) = Just row -> OccursIn edge core ->
  lookupFiber @{nameEq} root (registry before) = Just row
r274CoreRootAtMember aligned grammar distinct row parent found OccursHere = found
r274CoreRootAtMember {nameEq} {keyEq} {root} (AlignedStep {first} {middle} request tag equation rest aligned)
    grammar distinct row parent found (OccursLater later) =
  r274CoreRootAtMember aligned (tailGrammar grammar) distinct row parent
    (trans (systemLocalUpdateForeign nameEq root (actionOwner request)
      (r274CoreHeadForeignToRoot request tag equation grammar distinct row parent found) first middle
      (applyActionLocalUpdate nameEq keyEq request first middle tag
        (checkedActionProjects nameEq keyEq request first middle tag equation))) found) later
  where
    0 tailGrammar : ActorLifecycleCore nameEq owner (MoreTransitions (Fired {before = first} {afterState = middle} nameEq keyEq request tag equation) rest) ->
      ActorLifecycleCore nameEq owner rest
    tailGrammar (CoreLifecycleStep _ _ _ _ tail) = tail
    tailGrammar (CoreYieldedRegistrationStep _ _ _ tail) = tail
    tailGrammar (CoreChildRetireStep _ _ _ _ _ _ _ tail) = tail
    tailGrammar (CoreChildRemoveStep _ _ _ _ _ _ _ tail) = tail

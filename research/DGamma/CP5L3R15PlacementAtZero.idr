module DGamma.CP5L3R15PlacementAtZero

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R15EarliestAtZero
import DGamma.CP5L3R15EmptyCoverageOccurrence
import DGamma.CP5L3R15EmptyRegistryGuards
import DGamma.CP5L3R15ZeroTraceEndpoint
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Native placement for empty order when each actual root birth is at
||| physical zero and the initial registry is empty. All four CP3 fields
||| are supplied; later lifecycle and supported child cases are impossible.
public export
0 l3r15PlacementAtZero : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, originalFinal, finalState : SystemState name key value world error} ->
  {original : Transitions initial originalFinal} -> {trace : Transitions initial finalState} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  bindings (registry initial) = [] -> SameExternalOrchestration nameEq original trace ->
  LifecycleActorsCovered [] trace ->
  ({root : name} -> {component : Component key value world error} ->
    (birth : LocatedActionOccurrence (OInsert root Root component) trace) -> locatedActionOrdinal birth = 0) ->
  CanonicalInputPlacement name key world error value nameEq keyEq finalState [] original trace
l3r15PlacementAtZero {name} {key} {world} {error} {value} {trace} nameEq keyEq empty external covered zero =
  MkCanonicalInputPlacement external earliest fresh
    (\birth, lifecycle, yes, owned => void (l3r15EmptyCoverageOccurrence covered lifecycle yes))
    (\n, parent, member, fiber, found, child => void (absurd member))
  where
    0 emptyAt : {root : name} -> {component : Component key value world error} ->
      (birth : LocatedActionOccurrence (OInsert root Root component) trace) ->
      bindings (registry (actionBeforeState birth)) = []
    emptyAt birth = replace {p = \state => bindings (registry state) = []}
      (l3r15ZeroTraceEndpoint (beforeActionOccurrence birth) (zero birth)) empty

    0 earliest : {root : name} -> {component : Component key value world error} ->
      (birth : LocatedActionOccurrence (OInsert root Root component) trace) ->
      EarliestAvailableRootBirth name key world error value nameEq keyEq trace root component birth
    earliest {root} {component} birth = l3r15EarliestAtZero nameEq keyEq birth (zero birth)
      (fst (l3r15EmptyRegistryGuards nameEq keyEq root component (actionBeforeState birth) (emptyAt birth)))

    0 fresh : {root : name} -> {component : Component key value world error} ->
      (birth : LocatedActionOccurrence (OInsert root Root component) trace) ->
      lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error}
        @{nameEq} root (registry (actionBeforeState birth)) = Nothing
    fresh {root} {component} birth =
      snd (l3r15EmptyRegistryGuards nameEq keyEq root component (actionBeforeState birth) (emptyAt birth))

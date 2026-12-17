module DGamma.CP5L3R52CommittedValidity

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| The literal committed view of a found row is valid at this state.
public export
0 l3r52CommittedValidity :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  (state : SystemState name key value world error) ->
  (cell : Fiber name key value world error) ->
  (view : View name (dependencies (componentDependencies (fiberComponent cell)))) ->
  lookupFiber @{nameEq} actor (registry state) = Just cell ->
  committed (fiberLifecycle cell) = Just view ->
  registryWellFormed @{nameEq} @{keyEq} state = True ->
  viewBindingsInvariant @{nameEq} @{keyEq} {value = value} {world = world} {error = error} (dependencies (componentDependencies (fiberComponent cell))) view (registry state) = True
l3r52CommittedValidity {value} {world} {error} nameEq keyEq actor (MkSystemState ambient fibers) cell view found committedHit valid =
  committedViewBindingsValid nameEq keyEq cell fibers view
    (viewsInvariantLookup nameEq keyEq actor cell (registryFibers {value = value} {world = world} {error = error} fibers) fibers
      (lookupFiberEntries nameEq actor cell fibers found)
      (sourceViewsFromWellFormed nameEq keyEq ambient fibers valid)) committedHit

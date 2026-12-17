module DGamma.CP5L3R47ReachedProviderOfDeclared

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4SupportQuiescence
import DGamma.CP5L3R47OriginalPairwiseProvision
import DGamma.CP5L3R47ProviderOfInstalled
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Trace totality installs each declared key at the actual Active row.
||| Validity propagated from the same trace identifies the runtime provider.
public export
0 l3r47ReachedProviderOfDeclared :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {state : SystemState name key value world error} ->
  (reached : ReachedFromEmpty name key world error value nameEq keyEq state) ->
  TraceComponentsTotal nameEq keyEq (reachTrace reached) ->
  (actor : name) -> (cell : Fiber name key value world error) ->
  lookupFiber @{nameEq} actor (registry state) = Just cell ->
  isActive (fiberLifecycle cell) = True -> (wanted : key) ->
  Elem wanted (dependencies (componentProvisions (fiberComponent cell))) ->
  providerOf @{nameEq} @{keyEq} {value = value} {world = world} {error = error}
    wanted (registry state) = Just actor
l3r47ReachedProviderOfDeclared nameEq keyEq reached traceTotal actor cell found active wanted provision =
  l3r47ProviderOfInstalled nameEq keyEq wanted (registry state)
    (l3r47OriginalPairwiseProvision nameEq keyEq (reachTrace reached) (reachAligned reached) (reachInitialWellFormed reached))
    actor cell found active
    (reachedActiveFibersProvideAll nameEq keyEq reached traceTotal actor cell found active wanted provision)

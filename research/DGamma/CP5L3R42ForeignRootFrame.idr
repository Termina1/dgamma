module DGamma.CP5L3R42ForeignRootFrame

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R42RootProjection
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| All native actions on a different raw key frame the entire lookup.
public export
0 l3r42ForeignRootFrame :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected : name) ->
  (action : Action name key value world error) -> Not (selected = actionOwner action) ->
  (before, afterState : SystemState name key value world error) -> (tag : RuleTag) ->
  applyAction @{nameEq} @{keyEq} action before = Just (tag, afterState) ->
  l3r42RootProjection (lookupFiber {name} {key} {value} {world} {error} @{nameEq} selected (registry afterState)) =
  l3r42RootProjection (lookupFiber {name} {key} {value} {world} {error} @{nameEq} selected (registry before))
l3r42ForeignRootFrame nameEq keyEq selected action other before afterState tag raw =
  cong l3r42RootProjection (systemLocalUpdateForeign nameEq selected (actionOwner action) other before afterState
    (applyActionLocalUpdate nameEq keyEq action before afterState tag raw))

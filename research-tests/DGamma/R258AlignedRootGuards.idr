module DGamma.R258AlignedRootGuards

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R227AttachedFirstSource
import Decidable.Equality

%default total
%unbound_implicits off

||| Read declaration freedom and raw freshness from a real aligned
||| root insertion, at that insertion's own actual source state.
public export
0 r258AlignedRootGuards :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (root : name) -> (component : Component key value world error) ->
  (first : SystemState name key value world error) -> {middle, final : SystemState name key value world error} ->
  (edge : Transition first middle) -> (rest : Transitions middle final) ->
  AlignedTransitions name key world error value nameEq keyEq (MoreTransitions edge rest) ->
  transitionAction edge = OInsert root Root component ->
  (lookupFiber {name} {key} {value} {world} {error} @{nameEq} root (registry first) = Nothing,
   rootDeclaredProvisionsFree name key world error value keyEq component first = True)
r258AlignedRootGuards nameEq keyEq root component (MkSystemState ambient entries) edge rest aligned labelled =
  case sourceRootPlan nameEq keyEq root component ambient entries edge rest aligned labelled of
    (absent, (free, _)) => (absent, free)

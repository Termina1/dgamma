module DGamma.CP5L3R47ActiveAtLookup

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Decidable.Equality

%default total
%unbound_implicits off

||| Evaluate the all-name Active observation at a literal resident row.
public export
0 l3r47ActiveAtLookup :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (state : SystemState name key value world error) ->
  (actor : name) -> (cell : Fiber name key value world error) ->
  lookupFiber @{nameEq} actor (registry state) = Just cell ->
  supportedActiveAt @{nameEq} actor state = isActive (fiberLifecycle cell)
l3r47ActiveAtLookup nameEq state actor cell found = rewrite found in Refl

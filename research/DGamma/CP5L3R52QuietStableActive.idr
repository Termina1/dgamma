module DGamma.CP5L3R52QuietStableActive

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4SupportQuiescence
import Decidable.Equality

%default total
%unbound_implicits off

||| A stable provider in a quiet endpoint must be Active, not Unloading.
public export
0 l3r52QuietStableActive :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (state : SystemState name key value world error) -> quiet @{nameEq} @{keyEq} state = True ->
  (actor : name) -> (cell : Fiber name key value world error) ->
  lookupFiber @{nameEq} actor (registry state) = Just cell ->
  stableProvider (fiberLifecycle cell) = True -> isActive (fiberLifecycle cell) = True
l3r52QuietStableActive nameEq keyEq state quietEnd actor
    (MkFiber component parent bit table (Inactive outcome)) found stable = case stable of Refl impossible
l3r52QuietStableActive nameEq keyEq state quietEnd actor
    (MkFiber component parent bit table (Reloading rest accum view)) found stable = case stable of Refl impossible
l3r52QuietStableActive nameEq keyEq state quietEnd actor
    (MkFiber component parent bit table (Active accum view)) found stable = Refl
l3r52QuietStableActive nameEq keyEq state quietEnd actor
    cell@(MkFiber component parent bit table (Unloading accum view outcome)) found stable =
  case quietFiberFromState nameEq keyEq state quietEnd actor cell found of Refl impossible

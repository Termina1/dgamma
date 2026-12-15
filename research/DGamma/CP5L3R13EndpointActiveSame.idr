module DGamma.CP5L3R13EndpointActiveSame

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Withdrawal retains the active bit: the original was uninstalled or absent,
||| and the target is absent. Outside withdrawal, related controls agree.
public export
0 l3r13EndpointActiveSame :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {original, canonical : SystemState name key value world error} ->
  (endpoint : CanonicalEndpointRelation name key world error value nameEq keyEq original canonical) ->
  (actor : name) -> supportedActiveAt @{nameEq} actor original = supportedActiveAt @{nameEq} actor canonical
l3r13EndpointActiveSame {name} {key} {world} {error} {value} nameEq keyEq {original} {canonical} endpoint actor =
  case isElem @{nameEq} actor (endpointWithdrawnNames endpoint) of
    Yes inside => withdrawn (endpointNamesWithdrawn endpoint actor inside)
    No outside => agree (lookupFiber {name} {key} {world} {error} {value} @{nameEq} actor (registry original))
      (lookupFiber {name} {key} {world} {error} {value} @{nameEq} actor (registry canonical))
      Refl Refl (endpointControlsOutside endpoint actor outside)
  where
    0 off : {deps : List key} -> {spec : CoeffectSpec key} ->
      (phase : Lifecycle key value world error name deps spec) -> installed phase = False -> isActive phase = False
    off (Inactive _) checked = Refl
    off (Reloading _ _ _) checked = Refl
    off (Active _ _) Refl impossible
    off (Unloading _ _ _) checked = Refl

    0 activity : {deps : List key} -> {spec : CoeffectSpec key} ->
      {left, right : Lifecycle key value world error name deps spec} ->
      LifecycleControlRelated left right -> isActive left = isActive right
    activity (InactiveControls outcome) = Refl
    activity (ReloadingControls remaining accumulator view) = Refl
    activity (ActiveControls accumulator view) = Refl
    activity (UnloadingControls accumulator view outcome) = Refl

    0 withdrawn : WithdrawnNameResult nameEq actor original canonical ->
      supportedActiveAt @{nameEq} actor original = supportedActiveAt @{nameEq} actor canonical
    withdrawn (VestigialNameWithdrawn fiber found _ inactive _ absent) =
      rewrite found in rewrite absent in off (fiberLifecycle fiber) inactive
    withdrawn (NameAlreadyAbsent sourceAbsent targetAbsent) =
      rewrite sourceAbsent in rewrite targetAbsent in Refl

    0 agree : (left, right : Maybe (Fiber name key value world error)) ->
      (0 foundL : lookupFiber {name} {key} {world} {error} {value} @{nameEq} actor (registry original) = left) ->
      (0 foundR : lookupFiber {name} {key} {world} {error} {value} @{nameEq} actor (registry canonical) = right) ->
      FiberControlMaybeRelated left right -> supportedActiveAt @{nameEq} actor original = supportedActiveAt @{nameEq} actor canonical
    agree _ _ foundL foundR NoControlFibers = rewrite foundL in rewrite foundR in Refl
    agree _ _ foundL foundR (SomeControlFibers (FibersControlRelated _ _ _ _ _ _ _ _ _ _ phase)) =
      rewrite foundL in rewrite foundR in activity phase

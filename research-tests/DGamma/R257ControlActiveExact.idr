module DGamma.R257ControlActiveExact

import DGamma.Calculus
import DGamma.CP3
import DGamma.Coeffects
import Decidable.Equality

%default total
%unbound_implicits off

||| Control equivalence retains the active bit at every raw name.
public export
0 r257ControlActiveExact :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> {left, right : SystemState name key value world error} ->
  ControlEquivalent name key world error value nameEq left right ->
  (actor : name) -> supportedActiveAt @{nameEq} actor left = supportedActiveAt @{nameEq} actor right
r257ControlActiveExact {name} {key} {world} {error} {value} nameEq {left} {right} controls actor =
  observe (lookupFiber @{nameEq} actor (registry left)) (lookupFiber @{nameEq} actor (registry right))
    Refl Refl (controlPointwise controls actor)
  where
    0 life : {deps : List key} -> {spec : CoeffectSpec key} ->
      {l, r : Lifecycle key value world error name deps spec} -> LifecycleControlRelated l r -> isActive l = isActive r
    life (InactiveControls outcome) = Refl
    life (ReloadingControls remaining accum views) = Refl
    life (ActiveControls accum views) = Refl
    life (UnloadingControls accum views outcome) = Refl

    0 observe : (l, r : Maybe (Fiber name key value world error)) ->
      lookupFiber @{nameEq} actor (registry left) = l ->
      lookupFiber @{nameEq} actor (registry right) = r ->
      FiberControlMaybeRelated l r -> supportedActiveAt @{nameEq} actor left = supportedActiveAt @{nameEq} actor right
    observe _ _ foundLeft foundRight NoControlFibers = rewrite foundLeft in rewrite foundRight in Refl
    observe _ _ foundLeft foundRight (SomeControlFibers (FibersControlRelated _ _ _ _ _ _ _ _ _ _ lifecycle)) =
      rewrite foundLeft in rewrite foundRight in life lifecycle

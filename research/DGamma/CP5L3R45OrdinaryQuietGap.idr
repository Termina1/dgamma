module DGamma.CP5L3R45OrdinaryQuietGap

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R45QuietLifeFields
import Decidable.Equality

%default total
%unbound_implicits off

||| Inspect just the one missing control field of a chosen ordinary pair.
||| Component equality identifies both lifecycle telescopes. Targets are
||| still independently computed in their own actual registries.
public export
0 L3R45OrdinaryQuietGap :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (raw : NameBijection name) ->
  (endL, endR : SystemState name key value world error) ->
  (cellL, cellR : Fiber name key value world error) ->
  fiberComponent cellL = fiberComponent cellR -> Type
L3R45OrdinaryQuietGap nameEq keyEq raw endL endR cellL@(MkFiber _ _ _ _ lifeL) cellR@(MkFiber _ _ _ _ lifeR) Refl =
  L3R45QuietLifeFields raw lifeL lifeR
    (targetFiber @{nameEq} @{keyEq} cellL (registry endL)) (targetFiber @{nameEq} @{keyEq} cellR (registry endR))

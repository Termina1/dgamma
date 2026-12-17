module DGamma.CP5L3R56EmptyOriginCapability

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| At one actual empty registry any two views of the same declaration
||| resolve identically: empty demand succeeds; otherwise the first read
||| is unavailable, irrespective of the selected provider names.
public export
0 l3r56EmptyOriginCapability :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> {deps : List key} ->
  (left, right : View name deps) -> (initial : SystemState name key value world error) ->
  (0 empty : bindings (registry initial) = []) ->
  resolveEffectValues @{keyEq} deps left (projectEffectState @{nameEq} initial) =
  resolveEffectValues @{keyEq} deps right (projectEffectState @{nameEq} initial)
l3r56EmptyOriginCapability nameEq keyEq EmptyView EmptyView initial empty = Refl
l3r56EmptyOriginCapability nameEq keyEq (ProviderView _ _) (ProviderView _ _)
    (MkSystemState _ (MkCoeffectContext entries _)) empty = case empty of
  Refl => Refl

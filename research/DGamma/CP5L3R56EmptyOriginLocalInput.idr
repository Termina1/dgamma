module DGamma.CP5L3R56EmptyOriginLocalInput

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R50AnchorLocalInput
import DGamma.Metatheory
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Only at the common empty start are the two callback inputs literally
||| identical: their ambient is the same coordinate, both rows absent.
public export
0 l3r56EmptyOriginLocalInput :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (provision : CoeffectSpec key) -> (left, right : name) ->
  (initial : SystemState name key value world error) ->
  (0 empty : bindings (registry initial) = []) ->
  l3r50AnchorLocalInput keyEq provision left (projectEffectState @{nameEq} initial) =
  l3r50AnchorLocalInput keyEq provision right (projectEffectState @{nameEq} initial)
l3r56EmptyOriginLocalInput nameEq keyEq provision left right (MkSystemState _ (MkCoeffectContext entries _)) empty =
  case empty of Refl => Refl

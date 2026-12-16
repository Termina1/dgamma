module DGamma.CP5L3R57SetRuntimeRelated

import DGamma.Coeffects
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Install the same returned local output in two observation-related
||| frames. Outside the actor, use each frame's original table function.
public export
0 l3r57SetRuntimeRelated :
  {name, key, world : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  (nextWorld : world) -> (nextTable : CoeffectContext key value) ->
  (left, right : EffectState name key value world) ->
  EffectStateRelated keyEq left right ->
  EffectStateRelated keyEq
    (setEffectTable @{nameEq} actor nextTable (setEffectAmbient nextWorld left))
    (setEffectTable @{nameEq} actor nextTable (setEffectAmbient nextWorld right))
l3r57SetRuntimeRelated nameEq keyEq actor nextWorld nextTable left right related =
  MkEffectStateRelated Refl (\selected => readWrite selected (decEq @{nameEq} selected actor) Refl)
  where
    0 readWrite : (selected : name) -> (decision : Dec (selected = actor)) ->
      decEq @{nameEq} selected actor = decision ->
      bindings (effectTables (setEffectTable @{nameEq} actor nextTable (setEffectAmbient nextWorld left)) selected) =
      bindings (effectTables (setEffectTable @{nameEq} actor nextTable (setEffectAmbient nextWorld right)) selected)
    readWrite _ (Yes Refl) observed = rewrite observed in Refl
    readWrite selected (No _) observed = rewrite observed in tablesExact related selected

module DGamma.CP5L3R56ClearEmptyRelated

import DGamma.Coeffects
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Clearing already-empty ordered entries is observationally invisible.
||| No equality between the entire table functions is needed.
public export
0 l3r56ClearEmptyRelated :
  {name, key, world : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  (state : EffectState name key value world) ->
  bindings (effectTables state actor) = [] ->
  EffectStateRelated keyEq state (setEffectTable @{nameEq} actor emptyContext state)
l3r56ClearEmptyRelated nameEq keyEq actor state empty =
  MkEffectStateRelated Refl (\selected => readCleared selected (decEq @{nameEq} selected actor) Refl)
  where
    0 readCleared : (selected : name) -> (decision : Dec (selected = actor)) ->
      decEq @{nameEq} selected actor = decision ->
      bindings (effectTables state selected) =
      bindings (effectTables (setEffectTable @{nameEq} actor emptyContext state) selected)
    readCleared _ (Yes Refl) observed = rewrite observed in empty
    readCleared _ (No _) observed = rewrite observed in Refl

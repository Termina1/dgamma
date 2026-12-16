module DGamma.CP5L3R57LocalInputRelated

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R50AnchorLocalInput
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Equality of the actual normalized callback input at a relation bridge.
public export
0 l3r57LocalInputRelated :
  {name, key, world : Type} -> {value : key -> Type} ->
  (keyEq : DecEq key) -> (provision : CoeffectSpec key) -> (actor : name) ->
  (left, right : EffectState name key value world) -> EffectStateRelated keyEq left right ->
  l3r50AnchorLocalInput keyEq provision actor left = l3r50AnchorLocalInput keyEq provision actor right
l3r57LocalInputRelated keyEq provision actor left right related =
  rewrite ambientExact related in
  rewrite canonicalNormalizationFromEqualBindings @{keyEq} provision
    (effectTables left actor) (effectTables right actor) (tablesExact related actor) in Refl

module DGamma.CP5L3R58IsolatedInput

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R50AnchorLocalInput
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Only the respective actor rows are normalized. The source worlds and
||| rows here belong to isolated images, not two physical tape cuts.
public export
0 l3r58IsolatedInput :
  {name, key, world : Type} -> {value : key -> Type} ->
  (keyEq : DecEq key) -> (provision : CoeffectSpec key) -> (actorL, actorR : name) ->
  (left, right : EffectState name key value world) ->
  effectAmbient left = effectAmbient right ->
  bindings (effectTables left actorL) = bindings (effectTables right actorR) ->
  l3r50AnchorLocalInput keyEq provision actorL left = l3r50AnchorLocalInput keyEq provision actorR right
l3r58IsolatedInput keyEq provision actorL actorR left right ambient rows =
  rewrite ambient in
  cong (MkLocalState (effectAmbient right)) (canonicalNormalizationFromEqualBindings @{keyEq} provision
    (effectTables left actorL) (effectTables right actorR) rows)

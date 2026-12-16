module DGamma.CP5L3R58EmptyCapabilityAgreement

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Once the literal declaration is empty, both isolated resolvers return
||| the exact same capability; no relation of the surrounding tables.
public export
0 l3r58EmptyCapabilityAgreement :
  {name, key, world : Type} -> {value : key -> Type} -> {deps : List key} ->
  (keyEq : DecEq key) -> (viewL, viewR : View name deps) ->
  (left, right : EffectState name key value world) -> deps = [] ->
  resolveEffectValues @{keyEq} deps viewL left = resolveEffectValues @{keyEq} deps viewR right
l3r58EmptyCapabilityAgreement _ EmptyView EmptyView _ _ _ = Refl
l3r58EmptyCapabilityAgreement _ (ProviderView _ _) _ _ _ Refl impossible

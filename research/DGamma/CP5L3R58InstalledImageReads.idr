module DGamma.CP5L3R58InstalledImageReads

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the exact native installed image, observing the owning guard
||| before projecting the ordered entries of its own row.
public export
0 l3r58InstalledImageReads :
  {name, key, world : Type} -> {value : key -> Type} -> {provision : CoeffectSpec key} ->
  (nameEq : DecEq name) -> (actor : name) -> (output : LocalState key value world provision) ->
  (input, image : EffectState name key value world) ->
  setEffectTable @{nameEq} actor (ownedValues (localTable output)) (setEffectAmbient (localWorld output) input) = image ->
  (effectAmbient image = localWorld output, bindings (effectTables image actor) = bindings (ownedValues (localTable output)))
l3r58InstalledImageReads nameEq actor output input image installed = inspect (decEq @{nameEq} actor actor) Refl
  where
    0 inspect : (seen : Dec (actor = actor)) -> decEq @{nameEq} actor actor = seen ->
      (effectAmbient image = localWorld output, bindings (effectTables image actor) = bindings (ownedValues (localTable output)))
    inspect (Yes Refl) observed = rewrite sym installed in (Refl, rewrite observed in Refl)
    inspect (No different) _ = void (different Refl)

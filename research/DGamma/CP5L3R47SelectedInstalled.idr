module DGamma.CP5L3R47SelectedInstalled

import DGamma.Calculus
import DGamma.Coeffects
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Read back the selected provider's installed key at the very row certified
||| by providerOfSound, rather than at an assumed corresponding table.
public export
0 l3r47SelectedInstalled :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {wanted : key} ->
  {actor : name} -> {fibers : Registry name key value world error} ->
  (sound : ProviderOfSound name key world error value nameEq keyEq wanted actor fibers) ->
  memberKey @{keyEq} wanted (ownedValues (fiberTable (providerOfFiber sound))) = True
l3r47SelectedInstalled {nameEq} {keyEq} {wanted} {value} {world} {error} {actor} {fibers} sound =
  trans (sym (cong (isJust {a = value wanted}) readValue)) (providerOfValue sound)
  where
    0 readValue :
      valueFromProvider @{nameEq} @{keyEq} {value = value} {world = world} {error = error} actor wanted fibers =
      lookupBinding @{keyEq} wanted (ownedValues (fiberTable (providerOfFiber sound)))
    readValue = rewrite providerOfLookup sound in Refl

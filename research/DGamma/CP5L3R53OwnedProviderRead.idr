module DGamma.CP5L3R53OwnedProviderRead

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Identify the actual provider query with the typed lookup of its hit row.
||| No lifecycle or equality between runs is used by this readback.
public export
0 l3r53OwnedProviderRead :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (provider : name) ->
  (wanted : key) -> (state : SystemState name key value world error) ->
  (cell : Fiber name key value world error) ->
  lookupFiber @{nameEq} provider (registry state) = Just cell ->
  providerValueAt @{nameEq} @{keyEq} provider wanted state =
    lookupBinding @{keyEq} wanted (ownedValues (fiberTable cell))
l3r53OwnedProviderRead nameEq keyEq provider wanted state cell found = rewrite found in Refl

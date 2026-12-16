module DGamma.CP5L3R52RequiredProviderPayloads

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Endpoint payload agreement only at providers selected for the demanded
||| keys, and only on their actual successful dependent lookups.
public export
0 L3R52RequiredProviderPayloads :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> NameBijection name ->
  SystemState name key value world error -> SystemState name key value world error -> List key -> Type
L3R52RequiredProviderPayloads {value} {world} {error} nameEq keyEq raw left right deps =
  (wanted : key) -> Elem wanted deps -> (provider : name) ->
  providerOf @{nameEq} @{keyEq} {value = value} {world = world} {error = error} wanted (registry left) = Just provider ->
  (providedL, providedR : value wanted) ->
  providerValueAt @{nameEq} @{keyEq} provider wanted left = Just providedL ->
  providerValueAt @{nameEq} @{keyEq} (renameForward raw provider) wanted right = Just providedR ->
  providedL = providedR

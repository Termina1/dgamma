module DGamma.CP5L3R15EmptyRegistryGuards

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Decidable.Equality

%default total
%unbound_implicits off

||| Both snapshot facts come from the registry's actual empty binding list.
public export
0 l3r15EmptyRegistryGuards : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (root : name) ->
  (component : Component key value world error) -> (state : SystemState name key value world error) ->
  bindings (registry state) = [] ->
  (rootDeclaredProvisionsFree name key world error value keyEq component state = True,
   lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error}
     @{nameEq} root (registry state) = Nothing)
l3r15EmptyRegistryGuards nameEq keyEq root component (MkSystemState ambient (MkCoeffectContext [] distinct)) Refl =
  (Refl, Refl)

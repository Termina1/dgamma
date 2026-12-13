module DGamma.CP5L3R6PresentRegistryKey

import DGamma.Calculus
import DGamma.Coeffects
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| A present original lookup is covered by the registry's actual key list.
export
0 l3r6PresentRegistryKey :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (state : SystemState name key value world error) ->
  (actor : name) -> (fiber : Fiber name key value world error) ->
  (0 found : lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry state) = Just fiber) ->
  Elem actor (bindingKeys (bindings (registry state)))
l3r6PresentRegistryKey {name} {key} {value} {world} {error} nameEq
  (MkSystemState _ (MkCoeffectContext entries _)) actor fiber found =
    lookupJustElem @{nameEq} actor entries fiber found

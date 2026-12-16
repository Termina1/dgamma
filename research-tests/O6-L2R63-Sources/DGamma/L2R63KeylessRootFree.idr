module DGamma.L2R63KeylessRootFree

import Data.List
import Data.List.Elem
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.CP3

%default total
%unbound_implicits off

||| A root with no declared provisions has no provision conflict at any
||| particular state. This does not imply name freshness, permission, or
||| the ability to cross an earlier root input.
export
0 keylessRootFree : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ke : DecEq key) -> (component : Component key value world error) ->
  (0 noProvisions : dependencies (componentProvisions component) = []) ->
  (source : SystemState name key value world error) ->
  rootDeclaredProvisionsFree name key world error value ke component source = True
keylessRootFree {name} {key} {world} {error} {value} ke component noProvisions source =
  entriesFree (bindings (registry source))
  where
    0 entriesFree : (entries : List (Binding name (FiberAt name key value world error))) ->
      provisionsDisjointFrom {name} {key} {value} {world} {error} @{ke} (componentProvisions component) entries = True
    entriesFree [] = Refl
    entriesFree (Bind _ row :: tail) = rewrite noProvisions in entriesFree tail

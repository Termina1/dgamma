module DGamma.R271AvailableAt

import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects

%default total
%unbound_implicits off

||| Freshness and provision availability at the stated native cut of a
||| Root Insert, not before that cut or across an interval. Other edges
||| do not assert root availability.
public export
0 R271AvailableAt : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  SystemState name key value world error -> Action name key value world error -> Type
R271AvailableAt {name} {key} {world} {error} {value} nameEq keyEq before (OInsert root Root component) =
  (lookupFiber @{nameEq} {name} {key} {value} {world} {error} root (registry before) = Nothing,
   provisionsDisjointFrom @{keyEq} {name} {key} {value} {world} {error}
     (componentProvisions component) (bindings (registry before)) = True)
R271AvailableAt nameEq keyEq before _ = Unit

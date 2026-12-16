module DGamma.CP5L3R46RetiredClause

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Decidable.Equality

%default total
%unbound_implicits off

||| Retirement kills the clause for every predicate, without reading its parents or providers.
public export
0 l3r46RetiredClause :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (candidate : name -> Bool) ->
  (state : SystemState name key value world error) -> (actor : name) ->
  (cell : Fiber name key value world error) ->
  lookupFiber @{nameEq} actor (registry state) = Just cell -> retired cell = True ->
  supportClause @{nameEq} @{keyEq} candidate actor state = False
l3r46RetiredClause nameEq keyEq candidate state actor cell found closed =
  rewrite found in rewrite closed in Refl

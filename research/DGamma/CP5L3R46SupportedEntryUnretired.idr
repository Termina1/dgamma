module DGamma.CP5L3R46SupportedEntryUnretired

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R46RetiredClause
import Decidable.Equality

%default total
%unbound_implicits off

||| A true solution bit on an actual entry excludes retirement, even for an arbitrary solution.
public export
0 l3r46SupportedEntryUnretired :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (candidate : name -> Bool) ->
  (state : SystemState name key value world error) ->
  SupportSolution @{nameEq} @{keyEq} candidate state ->
  (actor : name) -> (cell : Fiber name key value world error) ->
  lookupFiber @{nameEq} actor (registry state) = Just cell -> candidate actor = True ->
  retired cell = False
l3r46SupportedEntryUnretired nameEq keyEq candidate state solution actor cell found hit =
  consume (retired cell) Refl
  where
    0 consume : (observed : Bool) -> retired cell = observed -> observed = False
    consume False observed = Refl
    consume True observed = case trans (sym hit)
      (trans (solution actor) (l3r46RetiredClause nameEq keyEq candidate state actor cell found observed)) of
        Refl impossible

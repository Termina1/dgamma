module DGamma.R237AlignedTapeIdentity

import DGamma.Calculus
import DGamma.Metatheory
import DGamma.R222SerialCheckedReplay
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Both edges use the *same* evaluator dictionaries and request. Compare
||| the total dependent checked observation, not arbitrary Fired witnesses.
public export
0 r237AlignedHeadIdentity : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (action : Action name key value world error) ->
  {first, left, right : SystemState name key value world error} -> {lt, rt : RuleTag} ->
  (0 le : checkedApplyAction @{nameEq} @{keyEq} action first = Just (lt, left)) ->
  (0 re : checkedApplyAction @{nameEq} @{keyEq} action first = Just (rt, right)) ->
  the (cut : SystemState name key value world error ** Transition first cut)
    (left ** Fired nameEq keyEq action lt le) = (right ** Fired nameEq keyEq action rt re)
r237AlignedHeadIdentity {name} {key} {world} {error} {value} nameEq keyEq action {first} {left} {right} {lt} {rt} le re =
  cong emit (totalObservation (lt, left) (rt, right) le re)
  where
    0 totalObservation : {kind : Type} -> {checked : Maybe kind} -> (l, r : kind) ->
      (0 p : checked = Just l) -> (0 q : checked = Just r) ->
      the (answer : kind ** checked = Just answer) (l ** p) = (r ** q)
    totalObservation _ _ Refl Refl = Refl

    0 emit : (answer : (RuleTag, SystemState name key value world error) **
        checkedApplyAction @{nameEq} @{keyEq} action first = Just answer) ->
      (cut : SystemState name key value world error ** Transition first cut)
    emit ((tag, next) ** exact) = (next ** Fired nameEq keyEq action tag exact)

module DGamma.R259ObserveEarly

import DGamma.Calculus
import DGamma.R259DecideRule
import DGamma.R259EarlyView
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

public export
r259ObserveEarly : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (before : SystemState name key value world error) ->
  (request : Action name key value world error) -> (expected : RuleTag) ->
  R259EarlyView nameEq keyEq before request expected
r259ObserveEarly {name} {key} {world} {error} {value} nameEq keyEq before request expected =
  classify (checkedApplyAction @{nameEq} @{keyEq} request before) Refl
  where
    classify : (observed : Maybe (RuleTag, SystemState name key value world error)) ->
      (0 checked : checkedApplyAction @{nameEq} @{keyEq} request before = observed) ->
      R259EarlyView nameEq keyEq before request expected
    classify Nothing checked = R259EarlyMissing checked
    classify (Just (actual, end)) checked = case r259DecideRule actual expected of
      Yes same => R259EarlyAgrees end (trans checked (cong (\tag => Just (tag, end)) same))
      No different => R259EarlyChanged actual end checked different

module DGamma.L2R72EvaluateCheckedAt

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R72CheckedAt

%default total
%unbound_implicits off

||| Execute the real checked rule, retaining the observed Nothing on
||| refusal and the actual reached state and tag on success.
export
evaluateCheckedAt : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (label : Action name key value world error) ->
  (before : SystemState name key value world error) ->
  Either (checkedApplyAction @{ne} @{ke} label before = Nothing) (CheckedAt ne ke label before)
evaluateCheckedAt {name} {key} {world} {error} {value} ne ke label before =
  observe (checkedApplyAction @{ne} @{ke} label before) Refl
  where
    observe : (seen : Maybe (RuleTag, SystemState name key value world error)) ->
      (actual : checkedApplyAction @{ne} @{ke} label before = seen) ->
      Either (checkedApplyAction @{ne} @{ke} label before = Nothing) (CheckedAt ne ke label before)
    observe Nothing actual = Left actual
    observe (Just (tag, after)) actual = Right (MkCheckedAt tag after actual)

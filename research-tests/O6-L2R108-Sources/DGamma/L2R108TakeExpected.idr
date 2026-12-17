module DGamma.L2R108TakeExpected

import Data.DPair
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R72CheckedAt
import DGamma.L2R72EvaluateExpected

%default total
%unbound_implicits off

||| Trial the real evaluator once. Transport erased positive evidence to its
||| observed endpoint; do not return a counterfactual erased prediction.
export
takeExpected : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (action : Action name key value world error) ->
  (current : SystemState name key value world error) -> (expected : RuleTag) ->
  (0 prop : SystemState name key value world error -> Type) ->
  (0 positive : Subset (SystemState name key value world error) (\next =>
    (checkedApplyAction @{ne} @{ke} action current = Just (expected, next), prop next))) ->
  Subset (SystemState name key value world error) (\next =>
    (checkedApplyAction @{ne} @{ke} action current = Just (expected, next), prop next))
takeExpected ne ke action current expected prop positive = case evaluateExpected ne ke action current expected of
  Left (Left refused) => void (absurd (trans (sym (fst (snd positive))) refused))
  Left (Right (seen ** mismatch)) => void (mismatch
    (justInjective (cong (map fst) (trans (sym (resultEquation seen)) (fst (snd positive))))))
  Right (next ** ran) => Element next (ran, replace {p = prop}
    (justInjective (cong (map snd) (trans (sym (fst (snd positive))) ran))) (snd (snd positive)))

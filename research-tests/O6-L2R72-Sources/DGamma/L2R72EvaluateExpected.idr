module DGamma.L2R72EvaluateExpected

import Data.DPair
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R72CheckedAt
import DGamma.L2R72EvaluateCheckedAt
import DGamma.L2R72RuleCode
import DGamma.L2R72RuleDecode
import DGamma.L2R72RuleCodeRoundTrip

%default total
%unbound_implicits off

||| Report checked refusal separately from a real result with another
||| rule tag (notably Iter, Divert or Raise instead of Finish).
export
evaluateExpected : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (action : Action name key value world error) ->
  (before : SystemState name key value world error) -> (expected : RuleTag) ->
  Either (Either (checkedApplyAction @{ne} @{ke} action before = Nothing)
    (seen : CheckedAt ne ke action before ** Not (resultTag seen = expected)))
    (after : SystemState name key value world error **
      checkedApplyAction @{ne} @{ke} action before = Just (expected, after))
evaluateExpected ne ke action before expected =
  case evaluateCheckedAt ne ke action before of
    Left refused => Left (Left refused)
    Right seen => case decEq @{the (DecEq Nat) %search} (ruleCode (resultTag seen)) (ruleCode expected) of
      No wrong => Left (Right (seen ** (\equal => wrong (cong ruleCode equal))))
      Yes match => Right (resultState seen **
        trans (resultEquation seen) (cong (\tag => Just (tag, resultState seen))
          (injective (trans (sym (ruleCodeRoundTrip (resultTag seen)))
            (trans (cong ruleDecode match) (ruleCodeRoundTrip expected))))))

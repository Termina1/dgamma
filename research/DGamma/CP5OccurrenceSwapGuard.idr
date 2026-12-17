module DGamma.CP5OccurrenceSwapGuard

import DGamma.Calculus
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.CP4DeletionFrameCore
import Decidable.Equality

%default total
%unbound_implicits off

private
0 sameObservedTag : (tag : RuleTag) -> observedRuleTagSame tag tag = Just Refl
sameObservedTag OInsertTag = Refl
sameObservedTag ORetireTag = Refl
sameObservedTag ORemoveTag = Refl
sameObservedTag LBeginTag = Refl
sameObservedTag LIterTag = Refl
sameObservedTag LFinishTag = Refl
sameObservedTag LDivertTag = Refl
sameObservedTag LRaiseTag = Refl
sameObservedTag LLeaveTag = Refl
sameObservedTag LUnloadTag = Refl

private
0 rejectWrongTag : {actual, expected : RuleTag} ->
  observedRuleTagSame actual expected = Nothing -> Not (actual = expected)
rejectWrongTag {actual} missing Refl = absurd (trans (sym (sameObservedTag actual)) missing)

||| A negative result refutes *every* exact early application of this action
||| with the source occurrence's tag, not merely a particular candidate state.
||| In particular, O-Insert cannot be moved past a guard that still blocks
||| its parent scope or provision at this cut (O-Insert and Lemma 71).
export
0 decideOccurrenceEarly :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (before : SystemState name key value world error) ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  Dec (CheckedEarlyApplication name key world error value nameEq keyEq before action tag)
decideOccurrenceEarly nameEq keyEq before action tag = inspect (checkedApplyAction @{nameEq} @{keyEq} action before) Refl
  where
    0 inspect : (seen : Maybe (RuleTag, SystemState name key value world error)) ->
      checkedApplyAction @{nameEq} @{keyEq} action before = seen ->
      Dec (CheckedEarlyApplication name key world error value nameEq keyEq before action tag)
    inspect Nothing equation = No (\(MkCheckedEarlyApplication _ ran) => absurd (trans (sym ran) equation))
    inspect (Just (actual, afterState)) equation with (observedRuleTagSame actual tag) proof observed
      inspect (Just (actual, afterState)) equation | Just same =
        Yes (MkCheckedEarlyApplication afterState (trans equation (cong (\branch => Just (branch, afterState)) same)))
      inspect (Just (actual, afterState)) equation | Nothing =
        No (\(MkCheckedEarlyApplication _ ran) => rejectWrongTag observed (ruleTagFromJust (trans (sym equation) ran)))

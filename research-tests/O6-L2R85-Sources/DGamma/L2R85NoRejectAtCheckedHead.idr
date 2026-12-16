module DGamma.L2R85NoRejectAtCheckedHead

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R72CheckedAt
import DGamma.L2R75ReplayRejection

%default total
%unbound_implicits off

||| First-step refusal and wrong tag contradict independently produced
||| success. If the evaluator proceeded, recurse at its own retained next
||| state, without replacing that state by the separate witness's target.
export
0 noRejectAtCheckedHead : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (action : Action name key value world error) -> (tag : RuleTag) ->
  (source, witnessTarget : SystemState name key value world error) ->
  (rest : List (Action name key value world error, RuleTag)) ->
  (0 positive : checkedApplyAction @{ne} @{ke} action source = Just (tag, witnessTarget)) ->
  (0 nextCannotReject : (next : SystemState name key value world error) ->
    (0 reached : checkedApplyAction @{ne} @{ke} action source = Just (tag, next)) ->
    ReplayRejection ne ke next rest -> Void) ->
  ReplayRejection ne ke source ((action, tag) :: rest) -> Void
noRejectAtCheckedHead ne ke action tag source witnessTarget rest positive _ (RejectedAction refused) =
  absurd (trans (sym positive) refused)
noRejectAtCheckedHead ne ke action tag source witnessTarget rest positive _ (RejectedTag seen mismatch) =
  mismatch (cong fst (injective (trans (sym (resultEquation seen)) positive)))
noRejectAtCheckedHead ne ke action tag source witnessTarget rest positive nextCannotReject (RejectedAfter next reached refusal) =
  nextCannotReject next reached refusal

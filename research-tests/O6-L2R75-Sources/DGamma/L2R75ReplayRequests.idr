module DGamma.L2R75ReplayRequests

import Data.List
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R75NativeRequests
import Data.DPair
import Data.Maybe
import DGamma.L2R72CheckedAt
import DGamma.L2R72EvaluateExpected
import DGamma.L2R75ReplayRejection
import DGamma.L2R75CheckedReplay

%default total
%unbound_implicits off

||| Actual checked execution, left to right. In particular a returned
||| LAdvance Iter/Divert/Raise cannot stand in for the requested Finish.
export
replayRequests : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (source : SystemState name key value world error) ->
  (requests : List (Action name key value world error, RuleTag)) ->
  Either (ReplayRejection ne ke source requests) (CheckedReplay source requests)
replayRequests ne ke source [] = Right (MkCheckedReplay source NoTransitions
  (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd source) Refl)
replayRequests ne ke source ((action, expected) :: later) =
  case evaluateExpected ne ke action source expected of
    Left (Left refusal) => Left (RejectedAction refusal)
    Left (Right (seen ** mismatch)) => Left (RejectedTag seen mismatch)
    Right (next ** checked) => case replayRequests ne ke next later of
      Left rejected => Left (RejectedAfter next checked rejected)
      Right (MkCheckedReplay final tail trail word) => Right (MkCheckedReplay final
        (MoreTransitions (Fired ne ke action expected checked) tail)
        (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep source (Fired ne ke action expected checked) tail trail)
        (cong ((action, expected) ::) word))

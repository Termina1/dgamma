module DGamma.L2R78PrependRetainedFinish

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R10OrdinalData
import DGamma.L2R75NativeRequests
import DGamma.L2R75CheckedReplay
import DGamma.L2R78RetainedFinish

%default total
%unbound_implicits off

||| Preserve the successful Finish equation when constructing the reached
||| replay tape. No evaluation or cast on the resulting state is done here.
export
prependRetainedFinish : (source, after : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 checked : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
    (LAdvance 2) source = Just (LFinishTag, after)) ->
  (requested, rest : List (Action Nat Bool (\_ => Unit) Unit String, RuleTag)) ->
  (0 exact : requested = (LAdvance 2, LFinishTag) :: rest) ->
  CheckedReplay after rest -> (core : CheckedReplay source requested ** RetainedFinish core)
prependRetainedFinish source after checked requested rest exact (MkCheckedReplay final tail trail word) =
  (MkCheckedReplay final (MoreTransitions edge tail)
    (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep source edge tail trail)
    (trans (cong ((LAdvance 2, LFinishTag) ::) word) (sym exact)) ** MkRetainedFinish after checked tail Refl)
  where
    edge : Transition source after
    edge = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 2) LFinishTag checked

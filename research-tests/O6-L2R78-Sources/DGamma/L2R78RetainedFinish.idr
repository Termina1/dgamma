module DGamma.L2R78RetainedFinish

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

%default total
%unbound_implicits off

||| A replay with a specific checked fixture-dictionary Finish at its
||| actual head. This attaches the equation to the native tape, not just
||| to its request word or to an equal-looking reached state.
public export
record RetainedFinish
  {source : SystemState Nat Bool (\_ => Unit) Unit String}
  {requests : List (Action Nat Bool (\_ => Unit) Unit String, RuleTag)}
  (core : CheckedReplay source requests) where
  constructor MkRetainedFinish
  0 retainedAfter : SystemState Nat Bool (\_ => Unit) Unit String
  0 retainedFinishCheck : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
    (LAdvance 2) source = Just (LFinishTag, retainedAfter)
  0 retainedRemainder : Transitions retainedAfter (replayedEnd core)
  0 retainedFinishHead : replayedTape core =
    MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 2) LFinishTag retainedFinishCheck) retainedRemainder

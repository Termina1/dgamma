module DGamma.L2R79RetainedBeginFinish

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

||| The two actual fixture-dictionary equations in the successful k=1
||| replay. Both Fired attachments are required on the same core tape.
public export
record RetainedBeginFinish
  {source : SystemState Nat Bool (\_ => Unit) Unit String}
  {requests : List (Action Nat Bool (\_ => Unit) Unit String, RuleTag)}
  (core : CheckedReplay source requests) where
  constructor MkRetainedBeginFinish
  0 retainedOpened : SystemState Nat Bool (\_ => Unit) Unit String
  0 retainedFinished : SystemState Nat Bool (\_ => Unit) Unit String
  0 retainedBeginCheck : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
    (LBegin 2) source = Just (LBeginTag, retainedOpened)
  0 retainedNextCheck : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
    (LAdvance 2) retainedOpened = Just (LFinishTag, retainedFinished)
  0 retainedControls : Transitions retainedFinished (replayedEnd core)
  0 retainedBeginHead : replayedTape core =
    MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 2) LBeginTag retainedBeginCheck)
      (MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 2) LFinishTag retainedNextCheck) retainedControls)

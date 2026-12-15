module DGamma.L2R79PrependRetainedBegin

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
import DGamma.L2R79RetainedBeginFinish

%default total
%unbound_implicits off

||| Prepend the two checked applications to the actual tail returned by
||| the common replay evaluator, retaining both Fired equations exactly.
export
prependRetainedBegin : (source, opened, finished : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 begin : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
    (LBegin 2) source = Just (LBeginTag, opened)) ->
  (0 finish : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
    (LAdvance 2) opened = Just (LFinishTag, finished)) ->
  (requested, rest : List (Action Nat Bool (\_ => Unit) Unit String, RuleTag)) ->
  (0 exact : requested = (LBegin 2, LBeginTag) :: (LAdvance 2, LFinishTag) :: rest) ->
  CheckedReplay finished rest -> (core : CheckedReplay source requested ** RetainedBeginFinish core)
prependRetainedBegin source opened finished begin finish requested rest exact (MkCheckedReplay final tail trail word) =
  (MkCheckedReplay final (MoreTransitions opening (MoreTransitions closing tail))
    (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep source opening (MoreTransitions closing tail)
      (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep opened closing tail trail))
    (trans (cong (\more => (LBegin 2, LBeginTag) :: (LAdvance 2, LFinishTag) :: more) word) (sym exact)) **
    MkRetainedBeginFinish opened finished begin finish tail Refl)
  where
    opening : Transition source opened
    opening = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 2) LBeginTag begin

    closing : Transition opened finished
    closing = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 2) LFinishTag finish

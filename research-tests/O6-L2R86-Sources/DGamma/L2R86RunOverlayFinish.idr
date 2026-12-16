module DGamma.L2R86RunOverlayFinish

import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4RuntimeBindings
import DGamma.L2R2CheckedSnapshot
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72CheckedAt
import DGamma.L2R72EvaluateExpected
import DGamma.L2R72RestoredPassage
import DGamma.L2R86RootOverlay
import DGamma.L2R86OriginalFinishPlan
import DGamma.L2R86FinishUnderOverlay
import DGamma.L2R86OriginalTwoFresh
import DGamma.L2R85RootDiffersFromOwner

%default total
%unbound_implicits off

||| Run the actual actor2 Finish once at the supplied reached opened
||| overlay. Retain its own checked equation and the ordered post-Finish
||| frame. The original plan and the independent witness are erased.
export
runOverlayFinish :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) ->
  (current : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 overlay : runtimeSnapshot current = rootOverlay (passageRoot (reachedPassage actual))
    (passageComponent (reachedPassage actual)) (runtimeSnapshot (oldFamily actual 2))) ->
  (0 valid : registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} current = True) ->
  CheckedSnapshotStep Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (LAdvance 2) current LFinishTag
    (rootOverlay (passageRoot (reachedPassage actual)) (passageComponent (reachedPassage actual)) (runtimeSnapshot (oldFamily actual 3)))
runOverlayFinish actual current overlay valid = case evaluateExpected (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 2) current LFinishTag of
  Left (Left refused) => void (absurd (trans (sym positive) refused))
  Left (Right (seen ** mismatch)) => void (mismatch (justInjective (cong (map fst) (trans (sym (resultEquation seen)) positive))))
  Right (finished ** checked) => MkCheckedSnapshotStep finished checked
    (trans (justInjective (cong (map (\pair => runtimeSnapshot (snd pair))) (trans (sym checked) positive))) (snapshotExact witness))
  where
    0 witness : CheckedSnapshotStep Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
      (LAdvance 2) current LFinishTag
      (rootOverlay (passageRoot (reachedPassage actual)) (passageComponent (reachedPassage actual)) (runtimeSnapshot (oldFamily actual 3)))
    witness = case originalFinishPlan (oldFamily actual) (passageOldPacket (reachedPassage actual)) of
      (_ ** (found, plan)) => finishUnderOverlay (fst fixtureDictionaries) (snd fixtureDictionaries) 2 (passageRoot (reachedPassage actual))
        (\same => rootDiffersFromOwner (oldFamily actual) (newFamily actual) (reachedPassage actual) (sym same))
        (passageComponent (reachedPassage actual)) (oldFamily actual 2) (oldFamily actual 3) current found plan
        (originalTwoFresh (oldFamily actual) (newFamily actual) (reachedPassage actual)) overlay valid

    0 positive : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LAdvance 2) current =
      Just (LFinishTag, snapshotAfter witness)
    positive = snapshotChecked witness

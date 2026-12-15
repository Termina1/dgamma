module DGamma.L2R86RunOverlayBegin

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
import DGamma.L2R86OriginalBeginPlan
import DGamma.L2R86BeginUnderOverlay
import DGamma.CP4DeletionSelectedForeignLifecycleBegin
import DGamma.L2R85RootDiffersFromOwner

%default total
%unbound_implicits off

||| Run the actual actor2 Begin once at the supplied reached Root
||| overlay. Retain its own checked equation and the ordered newly opened
||| frame. The original plan and the independent witness are erased.
export
runOverlayBegin :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) ->
  (current : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 overlay : runtimeSnapshot current = rootOverlay (passageRoot (reachedPassage actual))
    (passageComponent (reachedPassage actual)) (runtimeSnapshot (oldFamily actual 1))) ->
  (0 valid : registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} current = True) ->
  CheckedSnapshotStep Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (LBegin 2) current LBeginTag
    (rootOverlay (passageRoot (reachedPassage actual)) (passageComponent (reachedPassage actual)) (runtimeSnapshot (oldFamily actual 2)))
runOverlayBegin actual current overlay valid = case evaluateExpected (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 2) current LBeginTag of
  Left (Left refused) => void (absurd (trans (sym positive) refused))
  Left (Right (seen ** mismatch)) => void (mismatch (justInjective (cong (map fst) (trans (sym (resultEquation seen)) positive))))
  Right (opened ** checked) => MkCheckedSnapshotStep opened checked
    (trans (justInjective (cong (map (\pair => runtimeSnapshot (snd pair))) (trans (sym checked) positive))) (snapshotExact witness))
  where
    0 witness : CheckedSnapshotStep Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
      (LBegin 2) current LBeginTag
      (rootOverlay (passageRoot (reachedPassage actual)) (passageComponent (reachedPassage actual)) (runtimeSnapshot (oldFamily actual 2)))
    witness = case originalBeginPlan (oldFamily actual) (passageOldPacket (reachedPassage actual)) of
      (_ ** (found, plan)) => beginUnderOverlay (fst fixtureDictionaries) (snd fixtureDictionaries) 2 (passageRoot (reachedPassage actual))
        (\same => rootDiffersFromOwner (oldFamily actual) (newFamily actual) (reachedPassage actual) (sym same))
        (passageComponent (reachedPassage actual)) (oldFamily actual 1) (oldFamily actual 2) current found plan
        overlay valid

    0 positive : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LBegin 2) current =
      Just (LBeginTag, snapshotAfter witness)
    positive = snapshotChecked witness

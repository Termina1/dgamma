module DGamma.L2R90RunPacketControls

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4RuntimeBindings
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R72CheckedAt
import DGamma.L2R72EvaluateExpected
import DGamma.L2R85CheckedForeignLookup
import DGamma.L2R86OriginalBeginPlan
import DGamma.L2R86OriginalFinishPlan
import DGamma.L2R90BeginInChildFrame
import DGamma.L2R90ChildRootFrame
import DGamma.L2R90FinishInChildFrame

%default total
%unbound_implicits off

||| Run actor2's Begin and Finish once each, in order, from the actual
||| Child5 target. The two original plans rule out refusal or a different
||| tag, and only the ordered snapshots of predicted/reached states align.
export
runPacketControls :
  (old : Nat -> SystemState Nat Bool (\_ => Unit) Unit String) -> (packet : CoreNativePacket old) ->
  (root : Nat) -> {comp : Component Bool (\_ => Unit) Unit String} -> (0 notOwner : Not (root = 2)) -> (0 notChild : Not (root = 5)) ->
  (one : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 absent : lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String}
    {value = \_ => Unit} root (registry (old 0)) = Nothing) ->
  (0 childFrame : ChildRootFrame root comp (freshFiber (smallComponent False) (ChildOf 2)) (old 1) one) ->
  (0 valid : registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} one = True) ->
  {result : Type} ->
  ((two, three : SystemState Nat Bool (\_ => Unit) Unit String) ->
    (0 began : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LBegin 2) one = Just (LBeginTag, two)) ->
    (0 finished : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LAdvance 2) two = Just (LFinishTag, three)) ->
    (0 frame : ChildRootFrame root comp (freshFiber (smallComponent False) (ChildOf 2)) (old 3) three) -> result) -> result
runPacketControls old packet root {comp} notOwner notChild one absent childFrame valid {result} consume =
  case evaluateExpected (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 2) one LBeginTag of
    Left (Left refused) => void (absurd (trans (sym positiveBegin) refused))
    Left (Right (seen ** mismatch)) => void (mismatch
      (justInjective (cong (map fst) (trans (sym (resultEquation seen)) positiveBegin))))
    Right (two ** began) => runFinish two began
  where
    St : Type
    St = SystemState Nat Bool (\_ => Unit) Unit String

    row : Fiber Nat Bool (\_ => Unit) Unit String
    row = freshFiber (smallComponent False) (ChildOf 2)

    0 witnessBegin : Subset St (\two =>
      (checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LBegin 2) one = Just (LBeginTag, two),
       ChildRootFrame root comp row (old 2) two))
    witnessBegin = case originalBeginPlan old packet of
      (_ ** (found, plan)) => beginInChildFrame notOwner (old 1) (old 2) one found plan childFrame valid

    0 positiveBegin : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LBegin 2) one =
      Just (LBeginTag, Subset.fst witnessBegin)
    positiveBegin = fst (Subset.snd witnessBegin)

    0 oldFinishAbsent : lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit}
      {error = String} {value = \_ => Unit} root (registry (old 2)) = Nothing
    oldFinishAbsent = trans (checkedForeignLookup (fst fixtureDictionaries) (snd fixtureDictionaries) root (LBegin 2)
      LBeginTag (old 1) (old 2) notOwner (beginEdge packet))
      (trans (checkedForeignLookup (fst fixtureDictionaries) (snd fixtureDictionaries) root
        (OInsert 5 (ChildOf 2) (smallComponent False)) OInsertTag (old 0) (old 1) notChild (insertEdge packet)) absent)

    runFinish : (two : St) -> (0 began : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
      (LBegin 2) one = Just (LBeginTag, two)) -> result
    runFinish two began = case evaluateExpected (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 2) two LFinishTag of
      Left (Left refused) => void (absurd (trans (sym positiveFinish) refused))
      Left (Right (seen ** mismatch)) => void (mismatch
        (justInjective (cong (map fst) (trans (sym (resultEquation seen)) positiveFinish))))
      Right (three ** finished) => consume two three began finished (atFinish three finished)
      where
        0 frameBegin : ChildRootFrame root comp row (old 2) two
        frameBegin = MkChildRootFrame (childTail predicted) (oldChildHead predicted)
          (trans (justInjective (cong (map (\p => runtimeSnapshot (snd p))) (trans (sym began) positiveBegin)))
            (reachedChildHead predicted))
          where
            0 predicted : ChildRootFrame root comp row (old 2) (Subset.fst witnessBegin)
            predicted = snd (Subset.snd witnessBegin)

        0 witnessFinish : Subset St (\three =>
          (checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LAdvance 2) two = Just (LFinishTag, three),
           ChildRootFrame root comp row (old 3) three))
        witnessFinish = case originalFinishPlan old packet of
          (_ ** (found, plan)) => finishInChildFrame notOwner notChild (old 2) (old 3) two found plan oldFinishAbsent frameBegin
            (checkedActionTargetValid (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 2) one two LBeginTag began)

        0 positiveFinish : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LAdvance 2) two =
          Just (LFinishTag, Subset.fst witnessFinish)
        positiveFinish = fst (Subset.snd witnessFinish)

        0 atFinish : (three : St) -> (0 finished : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
          (LAdvance 2) two = Just (LFinishTag, three)) -> ChildRootFrame root comp row (old 3) three
        atFinish three finished = MkChildRootFrame (childTail predicted) (oldChildHead predicted)
          (trans (justInjective (cong (map (\p => runtimeSnapshot (snd p))) (trans (sym finished) positiveFinish)))
            (reachedChildHead predicted))
          where
            0 predicted : ChildRootFrame root comp row (old 3) (Subset.fst witnessFinish)
            predicted = snd (Subset.snd witnessFinish)

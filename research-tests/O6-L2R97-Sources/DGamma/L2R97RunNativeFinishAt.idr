module DGamma.L2R97RunNativeFinishAt

import Data.DPair
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.L2R71FinishPlan
import DGamma.L2R71NativeFinishPlan
import DGamma.L2R72CheckedAt
import DGamma.L2R72EvaluateExpected
import DGamma.L2R90ChildRootFrame
import DGamma.L2R95NativeLookupObservation
import DGamma.L2R95TransferRegistryAcceptance
import DGamma.L2R97FinishReplayReadback
import DGamma.L2R97NativeBeginAt
import DGamma.L2R97NativeFinishAt
import DGamma.L2R97ProveNativeFinishAt

%default total
%unbound_implicits off

||| Trial the observed LAdvance exactly once at the returned Begin state.
||| The erased witness starts from that Begin's opened row and inverts the
||| original checked Finish at its own decisions, not a fixture callback.
export
runNativeFinishAt : (0 beginName : DecEq Nat) -> (0 beginKey : DecEq Bool) ->
  (ne : DecEq Nat) -> (ke : DecEq Bool) -> {0 root : Nat} ->
  {0 moving, child : Component Bool (\_ => Unit) Unit String} ->
  {0 start, beforeBegin : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (0 old, oldAfter : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (current : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 notOwner : Not (root = 2)) -> (0 notChild : Not (root = 5)) ->
  (0 begin : NativeBeginAt beginName beginKey root moving child start old beforeBegin current) ->
  (0 actual : checkedApplyAction @{ne} @{ke} (LAdvance 2) old = Just (LFinishTag, oldAfter)) ->
  (0 absent : lookupFiber @{ne} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} root (registry old) = Nothing) ->
  Subset (SystemState Nat Bool (\_ => Unit) Unit String)
    (\next => NativeFinishAt ne ke root moving child old oldAfter current next (openedOwner begin))
runNativeFinishAt beginName beginKey ne ke {root} {moving} {child} old oldAfter current notOwner notChild begin actual absent =
  case evaluateExpected ne ke (LAdvance 2) current LFinishTag of
    Left (Left refused) => void (absurd (trans (sym positive) refused))
    Left (Right (seen ** mismatch)) => void (mismatch (justInjective (cong (map fst) (trans (sym (resultEquation seen)) positive))))
    Right (next ** ran) => Element next (observed next ran)
  where
    0 found : lookupFiber @{ne} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
      2 (registry old) = Just (openedOwner begin)
    found = trans (nativeLookupObservation ne beginName 2 old) (openedOnOriginal begin)

    0 readPlan : (0 state : SystemState Nat Bool (\_ => Unit) Unit String) ->
      (0 foundHere : lookupFiber @{ne} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
        2 (registry state) = Just (openedOwner begin)) ->
      (0 checked : checkedApplyAction @{ne} @{ke} (LAdvance 2) state = Just (LFinishTag, oldAfter)) ->
      FinishPlan ne ke 2 (worldState state) (registry state) (openedOwner begin) oldAfter
    readPlan (MkSystemState ambient cells) foundHere checked =
      nativeFinishPlan ne ke 2 ambient cells (openedOwner begin) oldAfter foundHere checked

    0 witness : Subset (SystemState Nat Bool (\_ => Unit) Unit String)
      (\next => NativeFinishAt ne ke root moving child old oldAfter current next (openedOwner begin))
    witness = proveNativeFinishAt ne ke root moving child old oldAfter current (openedOwner begin) notOwner notChild
      found actual (readPlan old found actual) absent (beginSuccessorFrame begin)
      (transferRegistryAcceptance beginName ne beginKey ke current (beginTargetValid begin))

    0 positive : checkedApplyAction @{ne} @{ke} (LAdvance 2) current = Just (LFinishTag, fst witness)
    positive = checkedFinishReplay (snd witness)

    0 observed : (next : SystemState Nat Bool (\_ => Unit) Unit String) ->
      (0 ran : checkedApplyAction @{ne} @{ke} (LAdvance 2) current = Just (LFinishTag, next)) ->
      NativeFinishAt ne ke root moving child old oldAfter current next (openedOwner begin)
    observed next ran = recordAt (replace {p = \state => NativeFinishAt ne ke root moving child old oldAfter current state (openedOwner begin)}
      (justInjective (cong (map snd) (trans (sym positive) ran))) (snd witness))
      where
        0 recordAt : (0 readback : NativeFinishAt ne ke root moving child old oldAfter current next (openedOwner begin)) ->
          NativeFinishAt ne ke root moving child old oldAfter current next (openedOwner begin)
        recordAt (MkNativeFinishAt original oldRead reachedRead plan exact _ ordered _) =
          MkNativeFinishAt original oldRead reachedRead plan exact ran ordered
            (checkedActionTargetValid ne ke (LAdvance 2) current next LFinishTag ran)

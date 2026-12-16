module DGamma.L2R97RunNativeBeginAt

import Data.DPair
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.L2R72CheckedAt
import DGamma.L2R72EvaluateExpected
import DGamma.L2R90ChildRootFrame
import DGamma.L2R95TransferRegistryAcceptance
import DGamma.L2R97NativeBeginAt
import DGamma.L2R97ProveNativeBeginAt

%default total
%unbound_implicits off

||| Trial the real LBegin of Owner2 exactly once at the supplied reached
||| Child5/Root source. Transport registry validity from the preceding
||| checked edge; do not identify the two edges' decisions.
export
runNativeBeginAt : (0 previousName : DecEq Nat) -> (0 previousKey : DecEq Bool) ->
  (ne : DecEq Nat) -> (ke : DecEq Bool) -> {0 root : Nat} ->
  {0 moving, child : Component Bool (\_ => Unit) Unit String} ->
  (0 old, oldAfter : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (current : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 notOwner : Not (root = 2)) ->
  (0 actual : checkedApplyAction @{ne} @{ke} (LBegin 2) old = Just (LBeginTag, oldAfter)) ->
  (0 frame : ChildRootFrame root moving (freshFiber child (ChildOf 2)) old current) ->
  (0 valid : registryWellFormed @{previousName} @{previousKey} current = True) ->
  Subset (SystemState Nat Bool (\_ => Unit) Unit String) (NativeBeginAt ne ke root moving child old oldAfter current)
runNativeBeginAt previousName previousKey ne ke {root} {moving} {child} old oldAfter current notOwner actual frame valid =
  case evaluateExpected ne ke (LBegin 2) current LBeginTag of
    Left (Left refused) => void (absurd (trans (sym positive) refused))
    Left (Right (seen ** mismatch)) => void (mismatch (justInjective (cong (map fst) (trans (sym (resultEquation seen)) positive))))
    Right (next ** ran) => Element next (observed next ran)
  where
    0 witness : Subset (SystemState Nat Bool (\_ => Unit) Unit String) (NativeBeginAt ne ke root moving child old oldAfter current)
    witness = proveNativeBeginAt ne ke root moving child old oldAfter current notOwner actual frame
      (transferRegistryAcceptance previousName ne previousKey ke current valid)

    0 positive : checkedApplyAction @{ne} @{ke} (LBegin 2) current = Just (LBeginTag, fst witness)
    positive = checkedBeginReplay (snd witness)

    0 observed : (next : SystemState Nat Bool (\_ => Unit) Unit String) ->
      (0 ran : checkedApplyAction @{ne} @{ke} (LBegin 2) current = Just (LBeginTag, next)) ->
      NativeBeginAt ne ke root moving child old oldAfter current next
    observed next ran = recordAt (replace {p = NativeBeginAt ne ke root moving child old oldAfter current}
      (justInjective (cong (map snd) (trans (sym positive) ran))) (snd witness))
      where
        0 recordAt : (0 readback : NativeBeginAt ne ke root moving child old oldAfter current next) ->
          NativeBeginAt ne ke root moving child old oldAfter current next
        recordAt (MkNativeBeginAt original owner ownerRead plan opened oldRead reachedRead _ ordered _) =
          MkNativeBeginAt original owner ownerRead plan opened oldRead reachedRead ran ordered
            (checkedActionTargetValid ne ke (LBegin 2) current next LBeginTag ran)

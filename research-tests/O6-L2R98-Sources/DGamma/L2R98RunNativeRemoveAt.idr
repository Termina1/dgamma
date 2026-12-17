module DGamma.L2R98RunNativeRemoveAt

import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4ProgressNoDeadlock
import DGamma.L2R72CheckedAt
import DGamma.L2R72EvaluateExpected
import DGamma.L2R90ChildRootFrame
import DGamma.L2R95TransferRegistryAcceptance
import DGamma.L2R98ChildHeadReads
import DGamma.L2R98NativeRemoveAt
import DGamma.L2R98NativeRemoveChildlessness
import DGamma.L2R98RemovedHeadFrame
import DGamma.L2R98RootOnlyFrame

%default total
%unbound_implicits off

||| Trial Remove once under the original Remove decisions at the reached
||| Retire target. Transport positive source validity and invert the
||| original childlessness guard, then read the actual checked result.
export
runNativeRemoveAt : (0 priorName : DecEq Nat) -> (0 priorKey : DecEq Bool) ->
  (ne : DecEq Nat) -> (ke : DecEq Bool) -> {0 root : Nat} ->
  {0 moving, child : Component Bool (\_ => Unit) Unit String} ->
  (0 old, oldAfter : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (current : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 frame : ChildRootFrame root moving (retireFiber (freshFiber child (ChildOf 2))) old current) ->
  (0 valid : registryWellFormed @{priorName} @{priorKey} current = True) ->
  (0 original : checkedApplyAction @{ne} @{ke} (ORemove 5) old = Just (ORemoveTag, oldAfter)) ->
  Subset (SystemState Nat Bool (\_ => Unit) Unit String)
    (\next => NativeRemoveAt ne ke root moving child old oldAfter current next)
runNativeRemoveAt priorName priorKey ne ke {moving} {child} old oldAfter current frame valid original =
  case evaluateExpected ne ke (ORemove 5) current ORemoveTag of
    Left (Left refused) => void (absurd (trans (sym positive) refused))
    Left (Right (seen ** mismatch)) => void (mismatch (justInjective (cong (map fst) (trans (sym (resultEquation seen)) positive))))
    Right (next ** ran) => Element next (MkNativeRemoveAt original (fst reads) (snd reads) (fst (snd clear)) (snd (snd clear)) ran
      (removedHeadFrame ne ke {moving} {row} old oldAfter current next frame original ran)
      (checkedActionTargetValid ne ke (ORemove 5) current next ORemoveTag ran))
  where
    0 row : Fiber Nat Bool (\_ => Unit) Unit String
    row = retireFiber (freshFiber child (ChildOf 2))

    0 reads : (lookupFiber @{ne} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
      5 (registry old) = Just row,
      lookupFiber @{ne} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
      5 (registry current) = Just row)
    reads = childHeadReads ne old current frame

    0 clear : (fiberParent (freshFiber {name = Nat} moving Root) = Root,
      hasChild @{ne} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} 5 (registry old) = False,
      hasChild @{ne} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} 5 (registry current) = False)
    clear = nativeRemoveChildlessness ne ke old oldAfter current frame original

    0 predicted : SystemState Nat Bool (\_ => Unit) Unit String
    predicted = MkSystemState (worldState current) (deleteBinding @{ne} 5 (registry current))

    0 raw : applyAction @{ne} @{ke} (ORemove 5) current = Just (ORemoveTag, predicted)
    raw = rewrite snd reads in rewrite snd (snd clear) in Refl

    0 positive : checkedApplyAction @{ne} @{ke} (ORemove 5) current = Just (ORemoveTag, predicted)
    positive = checkedFromRaw ne ke (ORemove 5) current predicted ORemoveTag
      (transferRegistryAcceptance priorName ne priorKey ke current valid) raw

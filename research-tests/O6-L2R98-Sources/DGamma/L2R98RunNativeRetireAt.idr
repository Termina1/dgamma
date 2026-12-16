module DGamma.L2R98RunNativeRetireAt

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
import DGamma.L2R98NativeRetireAt
import DGamma.L2R98RetiredHeadFrame

%default total
%unbound_implicits off

||| Use the original Retire's decisions for one reached trial. The two
||| head lookups and transferred positive validity exclude false refusal.
||| Read the checked equation and validity on the observed target.
export
runNativeRetireAt : (0 priorName : DecEq Nat) -> (0 priorKey : DecEq Bool) ->
  (ne : DecEq Nat) -> (ke : DecEq Bool) -> {0 root : Nat} ->
  {0 moving : Component Bool (\_ => Unit) Unit String} ->
  {0 row : Fiber Nat Bool (\_ => Unit) Unit String} ->
  (0 old, oldAfter : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (current : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 frame : ChildRootFrame root moving row old current) ->
  (0 valid : registryWellFormed @{priorName} @{priorKey} current = True) ->
  (0 original : checkedApplyAction @{ne} @{ke} (ORetire 5) old = Just (ORetireTag, oldAfter)) ->
  Subset (SystemState Nat Bool (\_ => Unit) Unit String)
    (\next => NativeRetireAt ne ke root moving row old oldAfter current next)
runNativeRetireAt priorName priorKey ne ke {moving} {row} old oldAfter current frame valid original =
  case evaluateExpected ne ke (ORetire 5) current ORetireTag of
    Left (Left refused) => void (absurd (trans (sym positive) refused))
    Left (Right (seen ** mismatch)) => void (mismatch (justInjective (cong (map fst) (trans (sym (resultEquation seen)) positive))))
    Right (next ** ran) => Element next (MkNativeRetireAt original (fst reads) (snd reads) ran
      (retiredHeadFrame ne ke {moving} {child = row} old oldAfter current next frame original ran)
      (checkedActionTargetValid ne ke (ORetire 5) current next ORetireTag ran))
  where
    0 reads : (lookupFiber @{ne} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
      5 (registry old) = Just row,
      lookupFiber @{ne} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
      5 (registry current) = Just row)
    reads = childHeadReads ne old current frame

    0 predicted : SystemState Nat Bool (\_ => Unit) Unit String
    predicted = MkSystemState (worldState current) (replaceBinding @{ne} 5 (retireFiber row) (registry current))

    0 raw : applyAction @{ne} @{ke} (ORetire 5) current = Just (ORetireTag, predicted)
    raw = rewrite snd reads in Refl

    0 positive : checkedApplyAction @{ne} @{ke} (ORetire 5) current = Just (ORetireTag, predicted)
    positive = checkedFromRaw ne ke (ORetire 5) current predicted ORetireTag
      (transferRegistryAcceptance priorName ne priorKey ke current valid) raw

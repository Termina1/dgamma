module DGamma.L2R90RunChildRetire

import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4ProgressNoDeadlock
import DGamma.CP4RuntimeBindings
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R72CheckedAt
import DGamma.L2R72EvaluateExpected
import DGamma.L2R77NativeChildRetireSnapshot
import DGamma.L2R90ChildRootFrame
import DGamma.L2R90ChildRootLookup

%default total
%unbound_implicits off

||| Run Child5 Retire at the true Finish target. The original source row
||| remains installed, and native replacement preserves the order while
||| changing the common Child5 head to its retired row.
export
runChildRetire : {root : Nat} -> (0 notChild : Not (root = 5)) ->
  {comp : Component Bool (\_ => Unit) Unit String} ->
  (old, oldRetired, current : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 found : lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String}
    {value = \_ => Unit} 5 (registry old) = Just (freshFiber (smallComponent False) (ChildOf 2))) ->
  (0 original : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (ORetire 5) old = Just (ORetireTag, oldRetired)) ->
  (0 frame : ChildRootFrame root comp (freshFiber (smallComponent False) (ChildOf 2)) old current) ->
  (0 valid : registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} current = True) ->
  Subset (SystemState Nat Bool (\_ => Unit) Unit String) (\next =>
    (checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (ORetire 5) current = Just (ORetireTag, next),
     ChildRootFrame root comp (retireFiber (freshFiber (smallComponent False) (ChildOf 2))) oldRetired next))
runChildRetire {root} notChild {comp} old oldRetired current found original frame valid =
  case evaluateExpected (fst fixtureDictionaries) (snd fixtureDictionaries) (ORetire 5) current ORetireTag of
    Left (Left refused) => void (absurd (trans (sym positive) refused))
    Left (Right (seen ** mismatch)) => void (mismatch
      (justInjective (cong (map fst) (trans (sym (resultEquation seen)) positive))))
    Right (next ** checked) => Element next (checked, retiredFrame next checked)
  where
    St : Type
    St = SystemState Nat Bool (\_ => Unit) Unit String

    row : Fiber Nat Bool (\_ => Unit) Unit String
    row = freshFiber (smallComponent False) (ChildOf 2)

    0 currentFound : lookupFiber @{fst fixtureDictionaries} 5 (registry current) = Just row
    currentFound = trans (childRootLookup 5 root (\same => notChild (sym same)) old current frame) found

    0 predicted : St
    predicted = MkSystemState (worldState current) (replaceBinding @{fst fixtureDictionaries} 5 (retireFiber row) (registry current))

    0 raw : applyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (ORetire 5) current = Just (ORetireTag, predicted)
    raw = rewrite currentFound in Refl

    0 positive : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (ORetire 5) current = Just (ORetireTag, predicted)
    positive = checkedFromRaw (fst fixtureDictionaries) (snd fixtureDictionaries) (ORetire 5) current predicted ORetireTag valid raw

    0 oldWrite : runtimeSnapshot oldRetired = MkRuntimeSnapshot (worldState old)
      (replaceEntries @{fst fixtureDictionaries} 5 (retireFiber row) (bindings (registry old)))
    oldWrite = nativeChildRetireSnapshot (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORetire 5) ORetireTag original) Refl found

    write : RuntimeSnapshot Nat Bool Unit String (\_ => Unit) -> RuntimeSnapshot Nat Bool Unit String (\_ => Unit)
    write (MkRuntimeSnapshot world rows) = MkRuntimeSnapshot world (replaceEntries @{fst fixtureDictionaries} 5 (retireFiber row) rows)

    0 retiredFrame : (next : St) -> (0 checked : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
      (ORetire 5) current = Just (ORetireTag, next)) -> ChildRootFrame root comp (retireFiber row) oldRetired next
    retiredFrame next checked = MkChildRootFrame (childTail frame)
      (trans oldWrite (trans (cong write (oldChildHead frame))
        (cong (\w => MkRuntimeSnapshot w (Bind 5 (retireFiber row) :: childTail frame)) (sym (cong snapshotWorld oldWrite)))))
      (trans (nativeChildRetireSnapshot (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORetire 5) ORetireTag checked)
          Refl currentFound)
        (trans (cong write (reachedChildHead frame))
          (cong (\w => MkRuntimeSnapshot w (Bind 5 (retireFiber row) :: Bind root (freshFiber comp Root) :: childTail frame))
            (sym (cong snapshotWorld oldWrite)))))

module DGamma.L2R90RunChildRemove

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
import DGamma.L2R76NativeChildRemoveSnapshot
import DGamma.L2R85CheckedRemoveNoChildren
import DGamma.L2R86RootOverlay
import DGamma.L2R90ChildRootFrame
import DGamma.L2R90ChildRootLookup

%default total
%unbound_implicits off

||| Run Child5 Remove at the reached Retire. The old checked Remove gives
||| childlessness; adding a Root with no parent cannot change that scan.
||| Deleting the shared Child5 head leaves precisely the moved Root head.
export
runChildRemove : {root : Nat} -> (0 notChild : Not (root = 5)) ->
  {comp : Component Bool (\_ => Unit) Unit String} ->
  (old, oldRemoved, current : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 found : lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String}
    {value = \_ => Unit} 5 (registry old) = Just (retireFiber (freshFiber (smallComponent False) (ChildOf 2)))) ->
  (0 original : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (ORemove 5) old = Just (ORemoveTag, oldRemoved)) ->
  (0 frame : ChildRootFrame root comp (retireFiber (freshFiber (smallComponent False) (ChildOf 2))) old current) ->
  (0 valid : registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} current = True) ->
  Subset (SystemState Nat Bool (\_ => Unit) Unit String) (\next =>
    (checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (ORemove 5) current = Just (ORemoveTag, next),
     runtimeSnapshot next = rootOverlay root comp (runtimeSnapshot oldRemoved)))
runChildRemove {root} notChild {comp} old oldRemoved current found original frame valid =
  case evaluateExpected (fst fixtureDictionaries) (snd fixtureDictionaries) (ORemove 5) current ORemoveTag of
    Left (Left refused) => void (absurd (trans (sym positive) refused))
    Left (Right (seen ** mismatch)) => void (mismatch
      (justInjective (cong (map fst) (trans (sym (resultEquation seen)) positive))))
    Right (next ** checked) => Element next (checked, removedOverlay next checked)
  where
    St : Type
    St = SystemState Nat Bool (\_ => Unit) Unit String

    row : Fiber Nat Bool (\_ => Unit) Unit String
    row = retireFiber (freshFiber (smallComponent False) (ChildOf 2))

    0 currentFound : lookupFiber @{fst fixtureDictionaries} 5 (registry current) = Just row
    currentFound = trans (childRootLookup 5 root (\same => notChild (sym same)) old current frame) found

    scan : List (Binding Nat (FiberAt Nat Bool (\_ => Unit) Unit String)) -> Bool
    scan = hasChildIn @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} 5

    0 noChild : hasChild @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String}
      {value = \_ => Unit} 5 (registry current) = False
    noChild = trans (cong scan (cong snapshotBindings (reachedChildHead frame)))
      (trans (sym (cong scan (cong snapshotBindings (oldChildHead frame))))
        (checkedRemoveNoChildren (fst fixtureDictionaries) (snd fixtureDictionaries) 5 old oldRemoved original))

    0 predicted : St
    predicted = MkSystemState (worldState current) (deleteBinding @{fst fixtureDictionaries} 5 (registry current))

    0 raw : applyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (ORemove 5) current = Just (ORemoveTag, predicted)
    raw = rewrite currentFound in rewrite noChild in Refl

    0 positive : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (ORemove 5) current = Just (ORemoveTag, predicted)
    positive = checkedFromRaw (fst fixtureDictionaries) (snd fixtureDictionaries) (ORemove 5) current predicted ORemoveTag valid raw

    deleteChild : RuntimeSnapshot Nat Bool Unit String (\_ => Unit) -> RuntimeSnapshot Nat Bool Unit String (\_ => Unit)
    deleteChild (MkRuntimeSnapshot world rows) = MkRuntimeSnapshot world (deleteEntries @{fst fixtureDictionaries} 5 rows)

    0 oldRead : runtimeSnapshot oldRemoved = MkRuntimeSnapshot (worldState old) (childTail frame)
    oldRead = trans (nativeChildRemoveSnapshot (Fired (fst fixtureDictionaries) (snd fixtureDictionaries)
      (ORemove 5) ORemoveTag original) Refl) (cong deleteChild (oldChildHead frame))

    0 removedOverlay : (next : St) -> (0 checked : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
      (ORemove 5) current = Just (ORemoveTag, next)) -> runtimeSnapshot next = rootOverlay root comp (runtimeSnapshot oldRemoved)
    removedOverlay next checked = trans (nativeChildRemoveSnapshot (Fired (fst fixtureDictionaries) (snd fixtureDictionaries)
      (ORemove 5) ORemoveTag checked) Refl) (trans (cong deleteChild (reachedChildHead frame))
        (cong (rootOverlay root comp) (sym oldRead)))

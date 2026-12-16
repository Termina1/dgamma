module DGamma.L2R90RunChildBirth

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4RuntimeBindings
import DGamma.L2R2CheckedSnapshot
import DGamma.L2R2SmallStates
import DGamma.L2R4InsertReplay
import DGamma.L2R10OrdinalData
import DGamma.L2R14ActionShapes
import DGamma.L2R15NativeInsertShape
import DGamma.L2R72CheckedAt
import DGamma.L2R72EvaluateExpected
import DGamma.L2R76RootInsertSnapshot
import DGamma.L2R90ChildGuardsAtEarlyRoot
import DGamma.L2R90ChildRootFrame

%default total
%unbound_implicits off

||| Run the Child5 request once at the real early target. Transport only
||| the guards beforehand; use the observed native tag and target to
||| establish the actual Child5-then-Root order.
export
runChildBirth :
  (root : Nat) -> (comp : Component Bool (\_ => Unit) Unit String) ->
  (before, born, early : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 notChild : Not (root = 5)) -> (0 notOwner : Not (root = 2)) ->
  (0 original : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
    (OInsert 5 (ChildOf 2) (smallComponent False)) before = Just (OInsertTag, born)) ->
  (0 inserted : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
    (OInsert root Root comp) before = Just (OInsertTag, early)) ->
  Subset (SystemState Nat Bool (\_ => Unit) Unit String) (\next =>
    (checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
      (OInsert 5 (ChildOf 2) (smallComponent False)) early = Just (OInsertTag, next),
     ChildRootFrame root comp (freshFiber (smallComponent False) (ChildOf 2)) born next))
runChildBirth root comp before born (MkSystemState ambient rows) notChild notOwner original inserted =
  case evaluateExpected (fst fixtureDictionaries) (snd fixtureDictionaries)
      (OInsert 5 (ChildOf 2) (smallComponent False)) (MkSystemState ambient rows) OInsertTag of
    Left (Left refused) => void (absurd (trans (sym positive) refused))
    Left (Right (seen ** mismatch)) => void (mismatch (justInjective (cong (map fst) (trans (sym (resultEquation seen)) positive))))
    Right (next ** checked) => Element next (checked, frame next checked)
  where
    St : Type
    St = SystemState Nat Bool (\_ => Unit) Unit String

    row : Fiber Nat Bool (\_ => Unit) Unit String
    row = freshFiber (smallComponent False) (ChildOf 2)

    0 witness : CheckedSnapshotStep Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
      (OInsert 5 (ChildOf 2) (smallComponent False)) (MkSystemState ambient rows) OInsertTag
      (MkRuntimeSnapshot ambient (Bind 5 row :: bindings rows))
    witness = case childGuardsAtEarlyRoot root comp before born (MkSystemState ambient rows)
        notChild notOwner original inserted of
      (absent, guards) => checkedInsertAtNativeGuards (fst fixtureDictionaries) (snd fixtureDictionaries)
        5 (ChildOf 2) (smallComponent False) ambient rows absent guards
        (checkedActionTargetValid (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert root Root comp)
          before (MkSystemState ambient rows) OInsertTag inserted)

    0 positive : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
      (OInsert 5 (ChildOf 2) (smallComponent False)) (MkSystemState ambient rows) = Just (OInsertTag, snapshotAfter witness)
    positive = snapshotChecked witness

    0 oldShape : runtimeSnapshot born = MkRuntimeSnapshot (worldState before) (Bind 5 row :: bindings (registry before))
    oldShape = nativeActionShapeSnapshot born original (nativeInsertShape (fst fixtureDictionaries) (snd fixtureDictionaries)
      5 (ChildOf 2) (smallComponent False) before born OInsertTag original)

    0 frame : (next : St) -> (0 checked : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
      (OInsert 5 (ChildOf 2) (smallComponent False)) (MkSystemState ambient rows) = Just (OInsertTag, next)) ->
      ChildRootFrame root comp row born next
    frame next checked = MkChildRootFrame (bindings (registry before))
      (trans oldShape (cong (\w => MkRuntimeSnapshot w (Bind 5 row :: bindings (registry before)))
        (sym (cong snapshotWorld oldShape))))
      (trans (nativeActionShapeSnapshot next checked (nativeInsertShape (fst fixtureDictionaries) (snd fixtureDictionaries)
        5 (ChildOf 2) (smallComponent False) (MkSystemState ambient rows) next OInsertTag checked))
        (trans (cong addChild (rootInsertSnapshot (fst fixtureDictionaries) (snd fixtureDictionaries) root comp
          before (MkSystemState ambient rows) OInsertTag inserted))
          (cong (\w => MkRuntimeSnapshot w (Bind 5 row :: Bind root (freshFiber comp Root) :: bindings (registry before)))
            (sym (cong snapshotWorld oldShape)))))
      where
        addChild : RuntimeSnapshot Nat Bool Unit String (\_ => Unit) -> RuntimeSnapshot Nat Bool Unit String (\_ => Unit)
        addChild (MkRuntimeSnapshot world entries) = MkRuntimeSnapshot world (Bind 5 row :: entries)

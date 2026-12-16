module DGamma.L2R97RunActualChild

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4RuntimeBindings
import DGamma.L2R2CheckedSnapshot
import DGamma.L2R4InsertReplay
import DGamma.L2R72CheckedAt
import DGamma.L2R72EvaluateExpected
import DGamma.L2R76RootInsertSnapshot
import DGamma.L2R86RootOverlay
import DGamma.L2R90ChildRootFrame
import DGamma.L2R93EmptyChildPayload
import DGamma.L2R95TransferRegistryAcceptance
import DGamma.L2R97ActualChildRootFrame
import DGamma.L2R97ChildGuardsUnderRoot

%default total
%unbound_implicits off

||| One Child5 trial, using the original Child5 evaluator's decisions. The
||| early Root has separate decisions; only positive registry validity
||| crosses between them. The successful target is the observed target.
export
runActualChild : (rootNe : DecEq Nat) -> (rootKe : DecEq Bool) -> (ne : DecEq Nat) -> (ke : DecEq Bool) -> (root : Nat) ->
  (moving, child : Component Bool (\_ => Unit) Unit String) ->
  (0 source, born : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (early : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 notChild : Not (root = 5)) -> (0 notOwner : Not (root = 2)) -> (0 empty : EmptyChildPayload child) ->
  (0 actual : checkedApplyAction @{ne} @{ke} (OInsert 5 (ChildOf 2) child) source = Just (OInsertTag, born)) ->
  (0 earlyRoot : checkedApplyAction @{rootNe} @{rootKe} (OInsert root Root moving) source = Just (OInsertTag, early)) ->
  Subset (SystemState Nat Bool (\_ => Unit) Unit String) (\next =>
    (checkedApplyAction @{ne} @{ke} (OInsert 5 (ChildOf 2) child) early = Just (OInsertTag, next),
     ChildRootFrame root moving (freshFiber child (ChildOf 2)) born next,
     registryWellFormed @{ne} @{ke} next = True))
runActualChild rootNe rootKe ne ke root moving child source born (MkSystemState ambient cells) notChild notOwner empty actual earlyRoot =
  case evaluateExpected ne ke (OInsert 5 (ChildOf 2) child) (MkSystemState ambient cells) OInsertTag of
    Left (Left refused) => void (absurd (trans (sym positive) refused))
    Left (Right (seen ** mismatch)) => void (mismatch (justInjective (cong (map fst) (trans (sym (resultEquation seen)) positive))))
    Right (next ** checked) => Element next (checked,
      actualChildRootFrame ne ke root moving child source born (MkSystemState ambient cells) next actual overlay checked,
      checkedActionTargetValid ne ke (OInsert 5 (ChildOf 2) child) (MkSystemState ambient cells) next OInsertTag checked)
  where
    0 overlay : runtimeSnapshot (MkSystemState ambient cells) = rootOverlay root moving (runtimeSnapshot source)
    overlay = rootInsertSnapshot rootNe rootKe root moving source (MkSystemState ambient cells) OInsertTag earlyRoot

    0 witness : CheckedSnapshotStep Nat Bool Unit String (\_ => Unit) ne ke
      (OInsert 5 (ChildOf 2) child) (MkSystemState ambient cells) OInsertTag
      (MkRuntimeSnapshot ambient (Bind 5 (freshFiber child (ChildOf 2)) :: bindings cells))
    witness = case childGuardsUnderRoot ne ke root moving child source born (MkSystemState ambient cells)
         notChild notOwner empty actual overlay of
      (absent, guards) => checkedInsertAtNativeGuards ne ke 5 (ChildOf 2) child ambient cells absent guards
        (transferRegistryAcceptance rootNe ne rootKe ke (MkSystemState ambient cells)
          (checkedActionTargetValid rootNe rootKe (OInsert root Root moving) source (MkSystemState ambient cells) OInsertTag earlyRoot))

    0 positive : checkedApplyAction @{ne} @{ke} (OInsert 5 (ChildOf 2) child) (MkSystemState ambient cells) =
      Just (OInsertTag, snapshotAfter witness)
    positive = snapshotChecked witness

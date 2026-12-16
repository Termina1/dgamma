module DGamma.L2R108RunActualChild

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
import DGamma.L2R108ChosenChildFrame
import DGamma.L2R108EmptyPayload
import DGamma.L2R95TransferRegistryAcceptance
import DGamma.L2R108ActualChildFrame
import DGamma.L2R108ChildGuardsUnderRoot

%default total
%unbound_implicits off

||| One chosen child trial, using the original chosen child evaluator's decisions. The
||| early Root has separate decisions; only positive registry validity
||| crosses between them. The successful target is the observed target.
export
runActualChild : {name, key, world, error : Type} -> {value : key -> Type} ->
  (rootNe : DecEq name) -> (rootKe : DecEq key) -> (ne : DecEq name) -> (ke : DecEq key) -> (owner, chosen, root : name) ->
  (moving, child : Component key value world error) ->
  (0 source, born : SystemState name key value world error) ->
  (early : SystemState name key value world error) ->
  (0 notChild : Not (root = chosen)) -> (0 notOwner : Not (root = owner)) -> (0 empty : EmptyPayload child) ->
  (0 actual : checkedApplyAction @{ne} @{ke} (OInsert chosen (ChildOf owner) child) source = Just (OInsertTag, born)) ->
  (0 earlyRoot : checkedApplyAction @{rootNe} @{rootKe} (OInsert root Root moving) source = Just (OInsertTag, early)) ->
  Subset (SystemState name key value world error) (\next =>
    (checkedApplyAction @{ne} @{ke} (OInsert chosen (ChildOf owner) child) early = Just (OInsertTag, next),
     ChosenChildFrame chosen root moving (freshFiber child (ChildOf owner)) born next,
     registryWellFormed @{ne} @{ke} next = True))
runActualChild {name} {key} {world} {error} {value} rootNe rootKe ne ke owner chosen root moving child source born (MkSystemState ambient cells) notChild notOwner empty actual earlyRoot =
  case evaluateExpected ne ke (OInsert chosen (ChildOf owner) child) (MkSystemState ambient cells) OInsertTag of
    Left (Left refused) => void (absurd (trans (sym positive) refused))
    Left (Right (seen ** mismatch)) => void (mismatch (justInjective (cong (map fst) (trans (sym (resultEquation seen)) positive))))
    Right (next ** checked) => Element next (checked,
      actualChildRootFrame ne ke owner chosen root moving child source born (MkSystemState ambient cells) next actual overlay checked,
      checkedActionTargetValid ne ke (OInsert chosen (ChildOf owner) child) (MkSystemState ambient cells) next OInsertTag checked)
  where
    0 overlay : runtimeSnapshot (MkSystemState ambient cells) = rootOverlay root moving (runtimeSnapshot source)
    overlay = rootInsertSnapshot rootNe rootKe root moving source (MkSystemState ambient cells) OInsertTag earlyRoot

    0 witness : CheckedSnapshotStep name key world error value ne ke
      (OInsert chosen (ChildOf owner) child) (MkSystemState ambient cells) OInsertTag
      (MkRuntimeSnapshot ambient (Bind chosen (freshFiber child (ChildOf owner)) :: bindings cells))
    witness = case childGuardsUnderRoot ne ke owner chosen root moving child source born (MkSystemState ambient cells)
         notChild notOwner empty actual overlay of
      (absent, guards) => checkedInsertAtNativeGuards ne ke chosen (ChildOf owner) child ambient cells absent guards
        (transferRegistryAcceptance rootNe ne rootKe ke (MkSystemState ambient cells)
          (checkedActionTargetValid rootNe rootKe (OInsert root Root moving) source (MkSystemState ambient cells) OInsertTag earlyRoot))

    0 positive : checkedApplyAction @{ne} @{ke} (OInsert chosen (ChildOf owner) child) (MkSystemState ambient cells) =
      Just (OInsertTag, snapshotAfter witness)
    positive = snapshotChecked witness

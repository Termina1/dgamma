module DGamma.L2R85SuffixRootAtSnapshot

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4RuntimeBindings
import DGamma.L2R2CheckedSnapshot
import DGamma.L2R4InsertReplay
import DGamma.L2R5Extensional
import DGamma.L2R85CheckedInsertGuards

%default total
%unbound_implicits off

||| Produce this Root request at the new ordered snapshot. Its native
||| name/provision guards are transported separately; no evaluator equality.
export
0 suffixRootAtSnapshot : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) -> (comp : Component key value world error) ->
  (before, after, current : SystemState name key value world error) ->
  (0 original : checkedApplyAction @{ne} @{ke} (OInsert actor Root comp) before = Just (OInsertTag, after)) ->
  (0 same : runtimeSnapshot before = runtimeSnapshot current) ->
  (0 valid : registryWellFormed @{ne} @{ke} current = True) ->
  CheckedSnapshotStep name key world error value ne ke (OInsert actor Root comp) current OInsertTag
    (MkRuntimeSnapshot (worldState current) (Bind actor (freshFiber comp Root) :: bindings (registry current)))
suffixRootAtSnapshot {name} {key} {world} {error} {value} ne ke actor comp before after (MkSystemState ambient cells) original same valid =
  case checkedInsertGuards ne ke actor Root comp before after original of
    (absent, guardOK) => checkedInsertAtNativeGuards ne ke actor Root comp ambient cells
      (trans (sym (extensionalLookup (snapshotIntoExtensional ne before (MkSystemState ambient cells) same) actor)) absent)
      (trans (sym (cong (provisionsDisjointFrom @{ke} {name} {key} {world} {error} {value} (componentProvisions comp))
        (cong snapshotBindings same))) guardOK) valid

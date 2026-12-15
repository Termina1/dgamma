module DGamma.L2R86RunGuardedRoot

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R2CheckedSnapshot
import DGamma.L2R4InsertReplay
import DGamma.L2R72AttemptRootInsert
import DGamma.L2R72EliminateRootTrial
import DGamma.L2R72RootInsertTrial

%default total
%unbound_implicits off

||| Run the actual Root trial only after independently deriving all three
||| source guards. Retain the checked equation for its observed endpoint.
export
runGuardedRoot : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (root : name) -> (comp : Component key value world error) ->
  (before : SystemState name key value world error) ->
  (0 absent : lookupFiber @{ne} {name} {key} {world} {error} {value} root (registry before) = Nothing) ->
  (0 allowed : provisionsDisjointFrom @{ke} {name} {key} {world} {error} {value}
    (componentProvisions comp) (bindings (registry before)) = True) ->
  (0 valid : registryWellFormed @{ne} @{ke} {name} {key} {world} {error} {value} before = True) ->
  Subset (SystemState name key value world error) (\next =>
    checkedApplyAction @{ne} @{ke} (OInsert root Root comp) before = Just (OInsertTag, next))
runGuardedRoot {name} {key} {world} {error} {value} ne ke root comp (MkSystemState ambient cells) absent allowed valid = eliminateRootTrial
  {ne} {ke} {root} {comp} {before = MkSystemState ambient cells}
  (\_ => Subset (SystemState name key value world error) (\next =>
    checkedApplyAction @{ne} @{ke} (OInsert root Root comp) (MkSystemState ambient cells) = Just (OInsertTag, next)))
  (\_, found => void (absurd (trans (sym found) absent)))
  (\_, refused => void (absurd (trans (sym (snapshotChecked (checkedInsertAtNativeGuards ne ke root Root comp
    ambient cells absent allowed valid))) refused)))
  (\next, _, checked => Element next checked)
  (attemptRootInsert ne ke root comp (MkSystemState ambient cells))

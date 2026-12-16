module DGamma.L2R100ReplaySuffixRoot

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4RuntimeBindings
import DGamma.L2R2CheckedSnapshot
import DGamma.L2R72CheckedAt
import DGamma.L2R72EvaluateExpected
import DGamma.L2R76RootInsertSnapshot
import DGamma.L2R85SuffixRootAtSnapshot

%default total
%unbound_implicits off

||| The erased original boundary indices are recovered from the original
||| Fired constructor, not by an evaluator call. Advance one actual suffix Root using its old checked Insert and source
||| snapshot agreement. Independent fresh/provision guards ensure the one
||| native evaluation returns the expected tag, without a paired frame.
export
replaySuffixRoot : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) -> (comp : Component key value world error) ->
  (0 old, oldAfter : SystemState name key value world error) ->
  (current : SystemState name key value world error) ->
  (0 original : checkedApplyAction @{ne} @{ke} (OInsert actor Root comp) old = Just (OInsertTag, oldAfter)) ->
  (0 same : runtimeSnapshot old = runtimeSnapshot current) ->
  (0 valid : registryWellFormed @{ne} @{ke} current = True) ->
  Subset (SystemState name key value world error) (\next =>
    (checkedApplyAction @{ne} @{ke} (OInsert actor Root comp) current = Just (OInsertTag, next),
     runtimeSnapshot oldAfter = runtimeSnapshot next))
replaySuffixRoot {name} {key} {world} {error} {value} ne ke actor comp old oldAfter current original same valid =
  case evaluateExpected ne ke (OInsert actor Root comp) current OInsertTag of
    Left (Left refused) => void (absurd (trans (sym positive) refused))
    Left (Right (seen ** mismatch)) => void (mismatch
      (justInjective (cong (map fst) (trans (sym (resultEquation seen)) positive))))
    Right (next ** checked) => Element next (checked,
      trans (rootInsertSnapshot ne ke actor comp old oldAfter OInsertTag original)
        (trans (cong extend same) (sym (rootInsertSnapshot ne ke actor comp current next OInsertTag checked))))
  where
    0 witness : CheckedSnapshotStep name key world error value ne ke (OInsert actor Root comp) current OInsertTag
      (MkRuntimeSnapshot (worldState current) (Bind actor (freshFiber comp Root) :: bindings (registry current)))
    witness = suffixRootAtSnapshot ne ke actor comp old oldAfter current original same valid

    0 positive : checkedApplyAction @{ne} @{ke} (OInsert actor Root comp) current = Just (OInsertTag, snapshotAfter witness)
    positive = snapshotChecked witness

    extend : RuntimeSnapshot name key world error value -> RuntimeSnapshot name key world error value
    extend (MkRuntimeSnapshot ambient entries) = MkRuntimeSnapshot ambient (Bind actor (freshFiber comp Root) :: entries)

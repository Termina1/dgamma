module DGamma.L2R100ReplaySuffixRetire

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4RuntimeBindings
import DGamma.L2R5Extensional
import DGamma.L2R5ExtensionalRetire
import DGamma.L2R72CheckedAt
import DGamma.L2R72EvaluateExpected
import DGamma.L2R85SuffixRetireSnapshots

%default total
%unbound_implicits off

||| The erased original boundary indices are recovered from the original
||| Fired constructor, not by an evaluator call. Advance one actual suffix Retire. The old checked edge and transported
||| row lookup prove the native tag; the two exact writes then preserve
||| ordered snapshot agreement for the actual returned state.
export
replaySuffixRetire : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
  (0 old, oldAfter : SystemState name key value world error) ->
  (current : SystemState name key value world error) ->
  (0 original : checkedApplyAction @{ne} @{ke} (ORetire actor) old = Just (ORetireTag, oldAfter)) ->
  (0 same : runtimeSnapshot old = runtimeSnapshot current) ->
  (0 valid : registryWellFormed @{ne} @{ke} current = True) ->
  Subset (SystemState name key value world error) (\next =>
    (checkedApplyAction @{ne} @{ke} (ORetire actor) current = Just (ORetireTag, next),
     runtimeSnapshot oldAfter = runtimeSnapshot next))
replaySuffixRetire {name} {key} {world} {error} {value} ne ke actor old oldAfter current original same valid =
  case evaluateExpected ne ke (ORetire actor) current ORetireTag of
    Left (Left refused) => void (absurd (trans (sym positive) refused))
    Left (Right (seen ** mismatch)) => void (mismatch
      (justInjective (cong (map fst) (trans (sym (resultEquation seen)) positive))))
    Right (next ** checked) => Element next (checked, suffixRetireSnapshots ne ke actor ORetireTag old oldAfter current next original checked same)
  where
    0 witness : CheckedExtensionalStep name key world error value ne ke (ORetire actor) current ORetireTag oldAfter
    witness = checkedRetireAcrossExtensional ne ke actor old oldAfter current ORetireTag original
      (snapshotIntoExtensional ne old current same) valid

    0 positive : checkedApplyAction @{ne} @{ke} (ORetire actor) current = Just (ORetireTag, extensionalAfter witness)
    positive = extensionalChecked witness

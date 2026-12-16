module DGamma.L2R85SuffixRetireSnapshots

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4RuntimeBindings
import DGamma.CP4DeletionBoundaryDeleted
import DGamma.L2R5Extensional
import DGamma.L2R14ActionShapes
import DGamma.L2R15NativeControlShapes

%default total
%unbound_implicits off

||| Once the transported Retire succeeds, retain its own target and show
||| ordered snapshots agree. Both native writes use the same looked-up row.
export
0 suffixRetireSnapshots : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) -> (tag : RuleTag) ->
  (before, after, current, next : SystemState name key value world error) ->
  (0 original : checkedApplyAction @{ne} @{ke} (ORetire actor) before = Just (tag, after)) ->
  (0 reached : checkedApplyAction @{ne} @{ke} (ORetire actor) current = Just (tag, next)) ->
  (0 same : runtimeSnapshot before = runtimeSnapshot current) ->
  runtimeSnapshot after = runtimeSnapshot next
suffixRetireSnapshots {name} {key} {world} {error} {value} ne ke actor tag (MkSystemState ambient source) after current next original reached same =
  case retireSuccessView ne ke actor ambient source tag after
    (checkedActionProjects ne ke (ORetire actor) (MkSystemState ambient source) after tag original) of
    MkRetireSuccessView row found => agree row found original reached same
  where
    0 agree : (row : Fiber name key value world error) ->
      (0 found : lookupFiber @{ne} {name} {key} {world} {error} {value} actor source = Just row) ->
      (0 oldCheck : checkedApplyAction @{ne} @{ke} (ORetire actor) (MkSystemState ambient source) = Just (tag, after)) ->
      (0 newCheck : checkedApplyAction @{ne} @{ke} (ORetire actor) current = Just (tag, next)) ->
      (0 snapshots : runtimeSnapshot (MkSystemState ambient source) = runtimeSnapshot current) ->
      runtimeSnapshot after = runtimeSnapshot next
    agree row found oldCheck newCheck snapshots = trans
      (nativeActionShapeSnapshot after oldCheck (nativeRetireShape ne ke actor row (MkSystemState ambient source) after tag found oldCheck))
      (trans (cong (writeRow row) snapshots)
        (sym (nativeActionShapeSnapshot next newCheck (nativeRetireShape ne ke actor row current next tag
          (trans (sym (extensionalLookup (snapshotIntoExtensional ne (MkSystemState ambient source) current snapshots) actor)) found) newCheck))))
      where
        writeRow : Fiber name key value world error -> RuntimeSnapshot name key world error value -> RuntimeSnapshot name key world error value
        writeRow fiber (MkRuntimeSnapshot worldState rows) = MkRuntimeSnapshot worldState (replaceEntries @{ne} actor (retireFiber fiber) rows)

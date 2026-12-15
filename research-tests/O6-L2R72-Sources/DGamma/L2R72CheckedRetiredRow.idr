module DGamma.L2R72CheckedRetiredRow

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4DeletionBoundaryDeleted

%default total
%unbound_implicits off

||| Read the checked Retire successor from the observed source row.
||| The exact successor and exact retired payload both follow from native Retire.
export
0 checkedRetiredRow : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
  (before, after : SystemState name key value world error) -> (row : Fiber name key value world error) ->
  (0 found : lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry before) = Just row) ->
  (0 actual : checkedApplyAction @{ne} @{ke} (ORetire actor) before = Just (ORetireTag, after)) ->
  lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry after) = Just (retireFiber row)
checkedRetiredRow ne ke actor (MkSystemState ambient cells) after row found actual =
  case retireSuccessView ne ke actor ambient cells ORetireTag after
    (checkedActionProjects ne ke (ORetire actor) (MkSystemState ambient cells) after ORetireTag actual) of
    MkRetireSuccessView observed native =>
      trans (lookupReplacedFiber @{ne} actor observed (retireFiber observed) cells native)
        (cong (Just . retireFiber) (justInjective (trans (sym native) found)))

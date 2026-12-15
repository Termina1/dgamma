module DGamma.L2R66CheckedRetireRoster

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP4DeletionBoundaryDeleted
import DGamma.CP4DeletionCommuteCore
import DGamma.L2R66DeclarationRoster
import DGamma.L2R66RosterReplaceRead

%default total
%unbound_implicits off

||| A Retire changes the native retirement flag, but leaves the declared
||| roster intact. Use the actual rule's success view to select the edit.
export
0 checkedRetireRoster : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
  (before, after : SystemState name key value world error) ->
  (0 done : checkedApplyAction @{ne} @{ke} (ORetire actor) before = Just (ORetireTag, after)) ->
  declarationRoster {name} {key} {world} {error} {value} (bindings (registry after)) =
  declarationRoster {name} {key} {world} {error} {value} (bindings (registry before))
checkedRetireRoster {name} {key} {world} {error} {value} ne ke actor (MkSystemState ambient cells) after done =
  case retireSuccessView ne ke actor ambient cells ORetireTag after
    (checkedActionProjects ne ke (ORetire actor) (MkSystemState ambient cells) after ORetireTag done) of
      MkRetireSuccessView row found => trans
        (cong (declarationRoster {name} {key} {world} {error} {value})
          (replaceBindingRuntimeBindings ne actor (retireFiber row) cells))
        (rosterReplaceRead ne actor row (retireFiber row) (bindings cells)
          (lookupFiberEntries ne actor row cells found) (fiberComponentRetire row))

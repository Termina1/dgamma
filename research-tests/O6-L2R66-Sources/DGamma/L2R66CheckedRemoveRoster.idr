module DGamma.L2R66CheckedRemoveRoster

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP4DeletionBoundaryDeleted
import DGamma.CP4DeletionCommuteCore
import DGamma.L2R66DeclarationRoster
import DGamma.L2R66RosterErase
import DGamma.L2R66RosterDeleteRead

%default total
%unbound_implicits off

||| Native Remove projects to first-hit erasure. The rule view gives the
||| actual successor; there is no equality to a separately assumed state.
export
0 checkedRemoveRoster : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
  (before, after : SystemState name key value world error) ->
  (0 done : checkedApplyAction @{ne} @{ke} (ORemove actor) before = Just (ORemoveTag, after)) ->
  declarationRoster {name} {key} {world} {error} {value} (bindings (registry after)) =
  rosterErase ne actor (declarationRoster {name} {key} {world} {error} {value} (bindings (registry before)))
checkedRemoveRoster {name} {key} {world} {error} {value} ne ke actor (MkSystemState ambient cells) after done =
  case removeSuccessView ne ke actor ambient cells ORemoveTag after
    (checkedActionProjects ne ke (ORemove actor) (MkSystemState ambient cells) after ORemoveTag done) of
      MkRemoveSuccessView _ _ _ _ => trans
        (cong (declarationRoster {name} {key} {world} {error} {value})
          (deleteBindingRuntimeBindings ne actor cells))
        (rosterDeleteRead ne actor (bindings cells))

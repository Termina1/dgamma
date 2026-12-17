module DGamma.L2R85CheckedRemoveNoChildren

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP4DeletionBoundaryDeleted

%default total
%unbound_implicits off

||| Inspect the actual no-children guard, not just the Remove rule tag.
export
0 checkedRemoveNoChildren : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
  (before, after : SystemState name key value world error) ->
  (0 checked : checkedApplyAction @{ne} @{ke} (ORemove actor) before = Just (ORemoveTag, after)) ->
  hasChild @{ne} {name} {key} {world} {error} {value} actor (registry before) = False
checkedRemoveNoChildren ne ke actor (MkSystemState ambient cells) after checked =
  case removeSuccessView ne ke actor ambient cells ORemoveTag after
    (checkedActionProjects ne ke (ORemove actor) (MkSystemState ambient cells) after ORemoveTag checked) of
    MkRemoveSuccessView row found removable noChild => noChild

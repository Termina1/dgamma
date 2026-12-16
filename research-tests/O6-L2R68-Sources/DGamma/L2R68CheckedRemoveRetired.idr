module DGamma.L2R68CheckedRemoveRetired

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.CP4DeletionSelectedDeletedOrchestration
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory

%default total
%unbound_implicits off

||| A successful checked Remove proves its observed source row retired.
||| The row comes from the same lookup, not just from the action's name.
export
0 checkedRemoveRetired : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
  (before, after : SystemState name key value world error) -> (row : Fiber name key value world error) ->
  (0 seen : lookupFiber @{ne} actor (registry before) = Just row) ->
  (0 ran : checkedApplyAction @{ne} @{ke} (ORemove actor) before = Just (ORemoveTag, after)) -> retired row = True
checkedRemoveRetired {name} {key} {world} {error} {value} ne ke actor (MkSystemState ambient cells) after row seen ran =
  case removeSourceView ne ke actor ambient cells ORemoveTag after
    (checkedActionProjects ne ke (ORemove actor) (MkSystemState ambient cells) after ORemoveTag ran) of
    MkRemoveSourceView observed found guard _ =>
      transport (trans (sym seen) found) (readRetired (retired observed) (isInactive (fiberLifecycle observed) && not (hasChild {name} {key} {world} {error} {value} @{ne} actor cells)) guard)
  where
    0 readRetired : (flag, rest : Bool) -> (flag && rest = True) -> flag = True
    readRetired True _ _ = Refl
    readRetired False _ Refl impossible

    0 transport : {observed : Fiber name key value world error} ->
      Just row = Just observed -> retired observed = True -> retired row = True
    transport Refl proved = proved

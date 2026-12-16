module DGamma.L2R66CheckedForeignRow

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Instantiated native non-owner readback. The checked edge, not any
||| proposed state replacement, determines what local update occurred.
export
0 checkedForeignRow : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (other : name) ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  (before, after : SystemState name key value world error) -> (0 apart : Not (other = actionOwner action)) ->
  (0 checked : checkedApplyAction @{ne} @{ke} action before = Just (tag, after)) ->
  lookupFiber {name} {key} {world} {error} {value} @{ne} other (registry after) =
  lookupFiber {name} {key} {world} {error} {value} @{ne} other (registry before)
checkedForeignRow ne ke other action tag before after apart checked =
  systemLocalUpdateForeign ne other (actionOwner action) apart before after
    (applyActionLocalUpdate ne ke action before after tag (checkedActionProjects ne ke action before after tag checked))

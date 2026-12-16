module DGamma.L2R66CheckedLiveRoster

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R66DeclarationRoster
import DGamma.L2R66LiveUpdateRoster

%default total
%unbound_implicits off

||| Obtain the native update from the checked edge itself and consume
||| producer-owned reads at the action's owner on both sides.
export
0 checkedLiveRoster : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (action : Action name key value world error) -> (tag : RuleTag) ->
  (before, after : SystemState name key value world error) ->
  (0 checked : checkedApplyAction @{ne} @{ke} action before = Just (tag, after)) ->
  (old, next : Fiber name key value world error) ->
  (0 beforeFound : lookupFiber {name} {key} {world} {error} {value} @{ne} (actionOwner action) (registry before) = Just old) ->
  (0 afterFound : lookupFiber {name} {key} {world} {error} {value} @{ne} (actionOwner action) (registry after) = Just next) ->
  declarationRoster {name} {key} {world} {error} {value} (bindings (registry after)) =
  declarationRoster {name} {key} {world} {error} {value} (bindings (registry before))
checkedLiveRoster ne ke action tag before after checked old next beforeFound afterFound =
  liveUpdateRoster ne (actionOwner action) (registry before) (registry after)
    (systemRegistryUpdate (applyActionLocalUpdate ne ke action before after tag
      (checkedActionProjects ne ke action before after tag checked)))
    old next beforeFound afterFound

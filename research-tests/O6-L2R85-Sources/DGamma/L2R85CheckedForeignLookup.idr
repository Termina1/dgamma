module DGamma.L2R85CheckedForeignLookup

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Lift the native single-row update frame through the checked wrapper.
export
0 checkedForeignLookup : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (wanted : name) ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  (a, b : SystemState name key value world error) ->
  (0 foreign : Not (wanted = actionOwner action)) ->
  (0 checked : checkedApplyAction @{ne} @{ke} action a = Just (tag, b)) ->
  lookupFiber @{ne} {name} {key} {world} {error} {value} wanted (registry b) =
  lookupFiber @{ne} {name} {key} {world} {error} {value} wanted (registry a)
checkedForeignLookup ne ke wanted action tag a b foreign checked =
  systemLocalUpdateForeign ne wanted (actionOwner action) foreign a b
    (applyActionLocalUpdate ne ke action a b tag (checkedActionProjects ne ke action a b tag checked))

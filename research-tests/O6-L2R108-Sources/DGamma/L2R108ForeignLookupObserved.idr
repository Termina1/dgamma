module DGamma.L2R108ForeignLookupObserved

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.L2R85CheckedForeignLookup
import DGamma.L2R91FixedRegistryLookupDecision

%default total
%unbound_implicits off

||| Change only the point observation; native evaluation uses its own pair.
export
0 foreignLookupObserved : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne, obs : DecEq name) -> (ke : DecEq key) -> (wanted : name) ->
  (op : Action name key value world error) -> (tag : RuleTag) -> (a, b : SystemState name key value world error) ->
  (0 other : Not (wanted = actionOwner op)) ->
  (0 actual : checkedApplyAction @{ne} @{ke} op a = Just (tag, b)) ->
  lookupFiber @{obs} {name} {key} {world} {error} {value} wanted (registry b) = lookupFiber @{obs} wanted (registry a)
foreignLookupObserved ne obs ke wanted op tag a b other actual =
  trans (fixedRegistryLookupDecision obs ne wanted (registry b))
    (trans (checkedForeignLookup ne ke wanted op tag a b other actual) (fixedRegistryLookupDecision ne obs wanted (registry a)))

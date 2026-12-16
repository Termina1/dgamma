module DGamma.L2R108ChildRetiredLookup

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4RuntimeBindings
import DGamma.L2R91FixedRegistryLookupDecision
import DGamma.L2R108ChildRetireSnapshot

%default total
%unbound_implicits off

||| Derive the new row from the actual replacement snapshot, then change
||| only the pointwise name observation, never the evaluator dictionary.
export
0 checkedChildRetireLookup : {name, key, world, error : Type} -> {value : key -> Type} -> (ne, obs : DecEq name) -> (ke : DecEq key) -> (chosen : name) ->
  (row : Fiber name key value world error) -> (a, b : SystemState name key value world error) ->
  (0 found : lookupFiber @{ne} {name} {key} {world} {error} {value}
    chosen (registry a) = Just row) ->
  (0 actual : checkedApplyAction @{ne} @{ke} (ORetire chosen) a = Just (ORetireTag, b)) ->
  lookupFiber @{obs} {name} {key} {world} {error} {value}
    chosen (registry b) = Just (retireFiber row)
checkedChildRetireLookup {name} {key} {world} {error} {value} ne obs ke chosen row a (MkSystemState ambient (MkCoeffectContext entries uniq)) found actual =
  trans (fixedRegistryLookupDecision obs ne chosen (MkCoeffectContext entries uniq))
    (trans (cong (lookupEntries @{ne} {value = FiberAt name key value world error} chosen)
      (cong snapshotBindings (checkedChildRetireSnapshot ne ke chosen row a
        (MkSystemState ambient (MkCoeffectContext entries uniq)) found actual)))
      (lookupReplaceEntries @{ne} chosen row (retireFiber row) (bindings (registry a)) (lookupFiberEntries ne chosen row (registry a) found)))

module DGamma.L2R93CheckedChildRetireLookup

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4RuntimeBindings
import DGamma.L2R76ResidentDecisionFrame
import DGamma.L2R93CheckedChildRetireSnapshot

%default total
%unbound_implicits off

||| Derive the new row from the actual replacement snapshot, then change
||| only the pointwise name observation, never the evaluator dictionary.
export
0 checkedChildRetireLookup : (ne, obs : DecEq Nat) -> (ke : DecEq Bool) ->
  (row : Fiber Nat Bool (\_ => Unit) Unit String) -> (a, b : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 found : lookupFiber @{ne} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    5 (registry a) = Just row) ->
  (0 actual : checkedApplyAction @{ne} @{ke} (ORetire 5) a = Just (ORetireTag, b)) ->
  lookupFiber @{obs} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    5 (registry b) = Just (retireFiber row)
checkedChildRetireLookup ne obs ke row a (MkSystemState ambient (MkCoeffectContext entries uniq)) found actual =
  trans (residentDecisionFrame obs ne 5 (retireFiber row) (MkSystemState ambient (MkCoeffectContext entries uniq)))
    (trans (cong (lookupEntries @{ne} {value = FiberAt Nat Bool (\_ => Unit) Unit String} 5)
      (cong snapshotBindings (checkedChildRetireSnapshot ne ke row a
        (MkSystemState ambient (MkCoeffectContext entries uniq)) found actual)))
      (lookupReplaceEntries @{ne} 5 row (retireFiber row) (bindings (registry a)) (lookupFiberEntries ne 5 row (registry a) found)))

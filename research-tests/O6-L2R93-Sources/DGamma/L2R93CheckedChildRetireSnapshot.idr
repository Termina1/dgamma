module DGamma.L2R93CheckedChildRetireSnapshot

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4RuntimeBindings
import DGamma.L2R14ActionShapes
import DGamma.L2R15NativeControlShapes

%default total
%unbound_implicits off

export
0 checkedChildRetireSnapshot : (ne : DecEq Nat) -> (ke : DecEq Bool) ->
  (row : Fiber Nat Bool (\_ => Unit) Unit String) -> (a, b : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 found : lookupFiber @{ne} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    5 (registry a) = Just row) ->
  (0 actual : checkedApplyAction @{ne} @{ke} (ORetire 5) a = Just (ORetireTag, b)) ->
  runtimeSnapshot b = MkRuntimeSnapshot (worldState a) (replaceEntries @{ne} 5 (retireFiber row) (bindings (registry a)))
checkedChildRetireSnapshot ne ke row a b found actual = nativeActionShapeSnapshot b actual
  (nativeRetireShape ne ke 5 row a b ORetireTag found actual)

module DGamma.L2R108ChildRetireSnapshot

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
0 checkedChildRetireSnapshot : {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) -> (ke : DecEq key) -> (chosen : name) ->
  (row : Fiber name key value world error) -> (a, b : SystemState name key value world error) ->
  (0 found : lookupFiber @{ne} {name} {key} {world} {error} {value}
    chosen (registry a) = Just row) ->
  (0 actual : checkedApplyAction @{ne} @{ke} (ORetire chosen) a = Just (ORetireTag, b)) ->
  runtimeSnapshot b = MkRuntimeSnapshot (worldState a) (replaceEntries @{ne} chosen (retireFiber row) (bindings (registry a)))
checkedChildRetireSnapshot {name} {key} {world} {error} {value} ne ke chosen row a b found actual = nativeActionShapeSnapshot b actual
  (nativeRetireShape ne ke chosen row a b ORetireTag found actual)

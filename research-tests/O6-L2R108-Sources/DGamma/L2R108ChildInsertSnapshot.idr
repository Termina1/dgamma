module DGamma.L2R108ChildInsertSnapshot

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4RuntimeBindings
import DGamma.L2R14ActionShapes
import DGamma.L2R15NativeInsertShape

%default total
%unbound_implicits off

||| Native prepend, for the observed child component rather than a fixture.
export
0 checkedChildBirthSnapshot : {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) -> (ke : DecEq key) -> (owner, chosen : name) ->
  (child : Component key value world error) -> (a, b : SystemState name key value world error) ->
  (0 actual : checkedApplyAction @{ne} @{ke} (OInsert chosen (ChildOf owner) child) a = Just (OInsertTag, b)) ->
  runtimeSnapshot b = MkRuntimeSnapshot (worldState a) (Bind chosen (freshFiber child (ChildOf owner)) :: bindings (registry a))
checkedChildBirthSnapshot {name} {key} {world} {error} {value} ne ke owner chosen child a b actual = nativeActionShapeSnapshot b actual
  (nativeInsertShape ne ke chosen (ChildOf owner) child a b OInsertTag actual)

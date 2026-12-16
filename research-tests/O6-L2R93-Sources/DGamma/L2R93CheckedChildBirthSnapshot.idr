module DGamma.L2R93CheckedChildBirthSnapshot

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
0 checkedChildBirthSnapshot : (ne : DecEq Nat) -> (ke : DecEq Bool) ->
  (child : Component Bool (\_ => Unit) Unit String) -> (a, b : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 actual : checkedApplyAction @{ne} @{ke} (OInsert 5 (ChildOf 2) child) a = Just (OInsertTag, b)) ->
  runtimeSnapshot b = MkRuntimeSnapshot (worldState a) (Bind 5 (freshFiber child (ChildOf 2)) :: bindings (registry a))
checkedChildBirthSnapshot ne ke child a b actual = nativeActionShapeSnapshot b actual
  (nativeInsertShape ne ke 5 (ChildOf 2) child a b OInsertTag actual)

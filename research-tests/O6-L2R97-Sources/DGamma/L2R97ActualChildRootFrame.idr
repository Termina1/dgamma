module DGamma.L2R97ActualChildRootFrame

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4RuntimeBindings
import DGamma.L2R86RootOverlay
import DGamma.L2R90ChildRootFrame
import DGamma.L2R93CheckedChildBirthSnapshot

%default total
%unbound_implicits off

||| Read the ordered heads from the two actual checked insertions. The
||| Child5 prepend comes after the moved Root, so Child5 is first in rows.
export
0 actualChildRootFrame : (ne : DecEq Nat) -> (ke : DecEq Bool) -> (root : Nat) ->
  (moving, child : Component Bool (\_ => Unit) Unit String) ->
  (source, born, early, reached : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 actual : checkedApplyAction @{ne} @{ke} (OInsert 5 (ChildOf 2) child) source = Just (OInsertTag, born)) ->
  (0 overlay : runtimeSnapshot early = rootOverlay root moving (runtimeSnapshot source)) ->
  (0 replayed : checkedApplyAction @{ne} @{ke} (OInsert 5 (ChildOf 2) child) early = Just (OInsertTag, reached)) ->
  ChildRootFrame root moving (freshFiber child (ChildOf 2)) born reached
actualChildRootFrame ne ke root moving child source born early reached actual overlay replayed =
  MkChildRootFrame (bindings (registry source))
    (trans beforeShape (cong (\ambient => MkRuntimeSnapshot ambient (Bind 5 row :: bindings (registry source))) oldWorld))
    (trans (checkedChildBirthSnapshot ne ke child early reached replayed)
      (trans (cong prepend overlay)
        (cong (\ambient => MkRuntimeSnapshot ambient (Bind 5 row :: Bind root (freshFiber moving Root) :: bindings (registry source))) oldWorld)))
  where
    0 row : Fiber Nat Bool (\_ => Unit) Unit String
    row = freshFiber child (ChildOf 2)

    0 beforeShape : runtimeSnapshot born = MkRuntimeSnapshot (worldState source) (Bind 5 row :: bindings (registry source))
    beforeShape = checkedChildBirthSnapshot ne ke child source born actual

    0 oldWorld : worldState source = worldState born
    oldWorld = sym (cong snapshotWorld beforeShape)

    0 prepend : RuntimeSnapshot Nat Bool Unit String (\_ => Unit) -> RuntimeSnapshot Nat Bool Unit String (\_ => Unit)
    prepend (MkRuntimeSnapshot ambient rows) = MkRuntimeSnapshot ambient (Bind 5 row :: rows)

module DGamma.L2R108ActualChildFrame

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4RuntimeBindings
import DGamma.L2R86RootOverlay
import DGamma.L2R108ChosenChildFrame
import DGamma.L2R108ChildInsertSnapshot

%default total
%unbound_implicits off

||| Read the ordered heads from the two actual checked insertions. The
||| chosen child prepend comes after the moved Root, so chosen child is first in rows.
export
0 actualChildRootFrame : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner, chosen, root : name) ->
  (moving, child : Component key value world error) ->
  (source, born, early, reached : SystemState name key value world error) ->
  (0 actual : checkedApplyAction @{ne} @{ke} (OInsert chosen (ChildOf owner) child) source = Just (OInsertTag, born)) ->
  (0 overlay : runtimeSnapshot early = rootOverlay root moving (runtimeSnapshot source)) ->
  (0 replayed : checkedApplyAction @{ne} @{ke} (OInsert chosen (ChildOf owner) child) early = Just (OInsertTag, reached)) ->
  ChosenChildFrame chosen root moving (freshFiber child (ChildOf owner)) born reached
actualChildRootFrame {name} {key} {world} {error} {value} ne ke owner chosen root moving child source born early reached actual overlay replayed =
  MkChosenChildFrame (bindings (registry source))
    (trans beforeShape (cong (\ambient => MkRuntimeSnapshot ambient (Bind chosen row :: bindings (registry source))) oldWorld))
    (trans (checkedChildBirthSnapshot ne ke owner chosen child early reached replayed)
      (trans (cong prepend overlay)
        (cong (\ambient => MkRuntimeSnapshot ambient (Bind chosen row :: Bind root (freshFiber moving Root) :: bindings (registry source))) oldWorld)))
  where
    0 row : Fiber name key value world error
    row = freshFiber child (ChildOf owner)

    0 beforeShape : runtimeSnapshot born = MkRuntimeSnapshot (worldState source) (Bind chosen row :: bindings (registry source))
    beforeShape = checkedChildBirthSnapshot ne ke owner chosen child source born actual

    0 oldWorld : worldState source = worldState born
    oldWorld = sym (cong snapshotWorld beforeShape)

    0 prepend : RuntimeSnapshot name key world error value -> RuntimeSnapshot name key world error value
    prepend (MkRuntimeSnapshot ambient rows) = MkRuntimeSnapshot ambient (Bind chosen row :: rows)

module DGamma.L2R76RootInsertSnapshot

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

||| Snapshot of the native insertion target. This forgets registry proof
||| fields, but keeps the actual world and ordered list including the root.
export
0 rootInsertSnapshot : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) -> (comp : Component key value world error) ->
  (before, after : SystemState name key value world error) -> (tag : RuleTag) ->
  (0 checked : checkedApplyAction @{ne} @{ke} (OInsert actor Root comp) before = Just (tag, after)) ->
  runtimeSnapshot after = MkRuntimeSnapshot (worldState before) (Bind actor (freshFiber comp Root) :: bindings (registry before))
rootInsertSnapshot ne ke actor comp before after tag checked =
  nativeActionShapeSnapshot after checked (nativeInsertShape ne ke actor Root comp before after tag checked)

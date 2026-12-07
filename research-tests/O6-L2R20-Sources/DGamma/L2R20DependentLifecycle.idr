module DGamma.L2R20DependentLifecycle

import Builtin
import Prelude.Types
import Prelude.Basics
import Prelude.Interfaces
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4DeletionCommuteCore
import DGamma.CP4DeletionSelectedForeignOrchestration
import DGamma.CP4ProgressNoDeadlock
import DGamma.CP4RuntimeBindings
import DGamma.CP5L2R1ChildRelocation
import DGamma.L2R14ActionShapes
import DGamma.L2R15OperationSnapshots
import DGamma.L2R18LifecycleShapes
import Data.Bool
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Decode the actual native checked insertion, rather than assuming a
||| related registry. Fresh Inactive registration preserves BOTH target
||| resolution and values at the given committed view, even when nonempty.
export
0 checkedInsertKeepsDependencies : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (inserted : name) -> (parent : Parent name) ->
  (component : Component key value world error) -> (deps : List key) -> (view : View name deps) ->
  (source, target : SystemState name key value world error) ->
  (0 actual : checkedApplyAction @{nameEq} @{keyEq} (OInsert inserted parent component) source = Just (OInsertTag, target)) ->
  (resolveView @{nameEq} @{keyEq} {value} {world} {error} deps (registry target) = resolveView @{nameEq} @{keyEq} {value} {world} {error} deps (registry source),
   resolveCommittedValues @{nameEq} @{keyEq} {value} {world} {error} deps view (registry target) = resolveCommittedValues @{nameEq} @{keyEq} {value} {world} {error} deps view (registry source))
checkedInsertKeepsDependencies {value} {world} {error} nameEq keyEq inserted parent component deps view
  (MkSystemState ambient fibers) target actual =
  case foreignInsertPlanView nameEq keyEq inserted parent component ambient fibers OInsertTag target
    (checkedActionProjects nameEq keyEq (OInsert inserted parent component) (MkSystemState ambient fibers) target OInsertTag actual) of
    MkForeignInsertPlanView absent guards =>
      (resolveViewInactiveInsert {value} {world} {error} nameEq keyEq deps inserted component parent fibers absent,
       resolveCommittedValuesInactiveInsert {value} {world} {error} nameEq keyEq deps view inserted component parent fibers absent)

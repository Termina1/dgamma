module DGamma.L2R86FinishProvisionGuard

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4RuntimeBindings
import DGamma.L2R15OperationSnapshots
import DGamma.L2R71FinishPlan
import DGamma.L2R86ProvisionBeforeWrite

%default total
%unbound_implicits off

||| Both original Finish outcomes preserve the actual provision scan.
||| The effectful case uses its real local result table, not a pure-Finish assumption.
export
0 finishProvisionGuard : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) -> (provision : CoeffectSpec key) ->
  (before, after : SystemState name key value world error) -> {row : Fiber name key value world error} ->
  (0 found : lookupFiber @{ne} {name} {key} {world} {error} {value} actor (registry before) = Just row) ->
  (0 plan : FinishPlan ne ke actor (worldState before) (registry before) row after) ->
  (0 allowed : provisionsDisjointFrom @{ke} {name} {key} {world} {error} {value} provision (bindings (registry after)) = True) ->
  provisionsDisjointFrom @{ke} {name} {key} {world} {error} {value} provision (bindings (registry before)) = True
finishProvisionGuard {name} {key} {world} {error} {value} ne ke actor provision (MkSystemState ambient cells) after found
    (EmptyFinishPlan {comp} {parent} {flag} {table} {acc} view _ reached) allowed =
  provisionBeforeWrite ne ke actor provision (MkFiber comp parent flag table (Reloading [] acc view)) new
    (MkSystemState ambient cells) after found Refl
    (cong snapshotBindings (trans (cong runtimeSnapshot reached) (nativeReplaceSnapshot ne actor new ambient cells))) allowed
  where
    new : Fiber name key value world error
    new = MkFiber comp parent flag table (Active acc view)
finishProvisionGuard {name} {key} {world} {error} {value} ne ke actor provision (MkSystemState ambient cells) after found
    (EffectFinishPlan {comp} {parent} {flag} {table} {acc} step view _ result undo _ _ _ reached) allowed =
  provisionBeforeWrite ne ke actor provision (MkFiber comp parent flag table (Reloading [step] acc view)) new
    (MkSystemState ambient cells) after found Refl
    (cong snapshotBindings (trans (cong runtimeSnapshot reached) (nativeReplaceSnapshot ne actor new (localWorld result) cells))) allowed
  where
    new : Fiber name key value world error
    new = MkFiber comp parent flag (localTable result) (Active (pushLocalUndo @{ke} (componentProvisions comp) acc undo) view)

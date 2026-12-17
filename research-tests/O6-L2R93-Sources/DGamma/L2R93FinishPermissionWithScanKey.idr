module DGamma.L2R93FinishPermissionWithScanKey

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R15OperationSnapshots
import DGamma.L2R71FinishPlan
import DGamma.L2R86ProvisionBeforeWrite

%default total
%unbound_implicits off

||| Keep the real Finish key dictionary in the reached effect/undo row.
||| The production scanner can use the late Root's separate key dictionary.
export
0 finishPermissionWithScanKey : (ne : DecEq Nat) -> (ke, scanKey : DecEq Bool) ->
  (moving : Component Bool (\_ => Unit) Unit String) -> (a, b : SystemState Nat Bool (\_ => Unit) Unit String) ->
  {row : Fiber Nat Bool (\_ => Unit) Unit String} -> (0 found : lookupFiber @{ne} 2 (registry a) = Just row) ->
  (0 plan : FinishPlan ne ke 2 (worldState a) (registry a) row b) ->
  (0 later : rootDeclaredProvisionsFree Nat Bool Unit String (\_ => Unit) scanKey moving b = True) ->
  rootDeclaredProvisionsFree Nat Bool Unit String (\_ => Unit) scanKey moving a = True
finishPermissionWithScanKey ne ke scanKey moving (MkSystemState ambient cells) b found
    (EmptyFinishPlan {comp} {parent} {flag} {table} {acc} view _ reached) later =
  provisionBeforeWrite ne scanKey 2 (componentProvisions moving) (MkFiber comp parent flag table (Reloading [] acc view)) new
    (MkSystemState ambient cells) b found Refl
    (cong snapshotBindings (trans (cong runtimeSnapshot reached) (nativeReplaceSnapshot ne 2 new ambient cells))) later
  where
    new : Fiber Nat Bool (\_ => Unit) Unit String
    new = MkFiber comp parent flag table (Active acc view)
finishPermissionWithScanKey ne ke scanKey moving (MkSystemState ambient cells) b found
    (EffectFinishPlan {comp} {parent} {flag} {table} {acc} step view _ result undo _ _ _ reached) later =
  provisionBeforeWrite ne scanKey 2 (componentProvisions moving) (MkFiber comp parent flag table (Reloading [step] acc view)) new
    (MkSystemState ambient cells) b found Refl
    (cong snapshotBindings (trans (cong runtimeSnapshot reached) (nativeReplaceSnapshot ne 2 new (localWorld result) cells))) later
  where
    new : Fiber Nat Bool (\_ => Unit) Unit String
    new = MkFiber comp parent flag (localTable result) (Active (pushLocalUndo @{ke} (componentProvisions comp) acc undo) view)

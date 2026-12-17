module DGamma.L2R93NativeFinishPermission

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R71FinishPlan
import DGamma.L2R71NativeFinishPlan
import DGamma.L2R93FinishPermissionWithScanKey

%default total
%unbound_implicits off

||| Inversion of the original checked Finish, with its own found owner.
export
0 nativeFinishPermission : (ne : DecEq Nat) -> (ke, scanKey : DecEq Bool) ->
  (moving : Component Bool (\_ => Unit) Unit String) -> (a, b : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (row : Fiber Nat Bool (\_ => Unit) Unit String) -> (0 found : lookupFiber @{ne} 2 (registry a) = Just row) ->
  (0 actual : checkedApplyAction @{ne} @{ke} (LAdvance 2) a = Just (LFinishTag, b)) ->
  (0 later : rootDeclaredProvisionsFree Nat Bool Unit String (\_ => Unit) scanKey moving b = True) ->
  rootDeclaredProvisionsFree Nat Bool Unit String (\_ => Unit) scanKey moving a = True
nativeFinishPermission ne ke scanKey moving (MkSystemState ambient cells) b row found actual later =
  finishPermissionWithScanKey ne ke scanKey moving (MkSystemState ambient cells) b found
    (nativeFinishPlan ne ke 2 ambient cells row b found actual) later

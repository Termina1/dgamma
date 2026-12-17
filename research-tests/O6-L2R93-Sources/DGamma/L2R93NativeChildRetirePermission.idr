module DGamma.L2R93NativeChildRetirePermission

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R86ProvisionBeforeWrite
import DGamma.L2R93CheckedChildRetireSnapshot

%default total
%unbound_implicits off

export
0 nativeChildRetirePermission : (ne : DecEq Nat) -> (ke, scanKey : DecEq Bool) ->
  (moving, child : Component Bool (\_ => Unit) Unit String) -> (a, b : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 found : lookupFiber @{ne} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    5 (registry a) = Just (freshFiber child (ChildOf 2))) ->
  (0 actual : checkedApplyAction @{ne} @{ke} (ORetire 5) a = Just (ORetireTag, b)) ->
  (0 later : rootDeclaredProvisionsFree Nat Bool Unit String (\_ => Unit) scanKey moving b = True) ->
  rootDeclaredProvisionsFree Nat Bool Unit String (\_ => Unit) scanKey moving a = True
nativeChildRetirePermission ne ke scanKey moving child a b found actual later =
  provisionBeforeWrite ne scanKey 5 (componentProvisions moving) (freshFiber child (ChildOf 2))
    (retireFiber (freshFiber child (ChildOf 2))) a b found Refl
    (cong snapshotBindings (checkedChildRetireSnapshot ne ke (freshFiber child (ChildOf 2)) a b found actual)) later

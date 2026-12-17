module DGamma.L2R108RetireBack

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R86ProvisionBeforeWrite
import DGamma.L2R108ChildRetireSnapshot

%default total
%unbound_implicits off

export
0 nativeChildRetirePermission : {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) -> (ke, scanKey : DecEq key) -> (owner, chosen : name) ->
  (moving, child : Component key value world error) -> (a, b : SystemState name key value world error) ->
  (0 found : lookupFiber @{ne} {name} {key} {world} {error} {value}
    chosen (registry a) = Just (freshFiber child (ChildOf owner))) ->
  (0 actual : checkedApplyAction @{ne} @{ke} (ORetire chosen) a = Just (ORetireTag, b)) ->
  (0 later : rootDeclaredProvisionsFree name key world error value scanKey moving b = True) ->
  rootDeclaredProvisionsFree name key world error value scanKey moving a = True
nativeChildRetirePermission {name} {key} {world} {error} {value} ne ke scanKey owner chosen moving child a b found actual later =
  provisionBeforeWrite ne scanKey chosen (componentProvisions moving) (freshFiber child (ChildOf owner))
    (retireFiber (freshFiber child (ChildOf owner))) a b found Refl
    (cong snapshotBindings (checkedChildRetireSnapshot ne ke chosen (freshFiber child (ChildOf owner)) a b found actual)) later

module DGamma.L2R108RemoveBack

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R14ActionShapes
import DGamma.L2R15NativeControlShapes
import DGamma.L2R92DeleteKeepsProvisionScan
import DGamma.L2R108EmptyPayload
import DGamma.L2R93EmptyDeclarationNoOverlap

%default total
%unbound_implicits off

||| Backwards along the actual deletion of the observed retired child row.
export
0 nativeChildRemovePermission : {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) -> (ke, scanKey : DecEq key) -> (owner, chosen : name) ->
  (moving, child : Component key value world error) -> (a, b : SystemState name key value world error) ->
  (0 empty : EmptyPayload child) ->
  (0 found : lookupFiber @{ne} {name} {key} {world} {error} {value}
    chosen (registry a) = Just (retireFiber (freshFiber child (ChildOf owner)))) ->
  (0 actual : checkedApplyAction @{ne} @{ke} (ORemove chosen) a = Just (ORemoveTag, b)) ->
  (0 later : rootDeclaredProvisionsFree name key world error value scanKey moving b = True) ->
  rootDeclaredProvisionsFree name key world error value scanKey moving a = True
nativeChildRemovePermission {name} {key} {world} {error} {value} ne ke scanKey owner chosen moving child a b empty found actual later =
  trans (sym (trans (cong scan rowsAfter)
    (deleteKeepsProvisionScan ne scanKey chosen (componentProvisions moving)
      (retireFiber (freshFiber child (ChildOf owner))) (bindings (registry a))
      (lookupFiberEntries ne chosen (retireFiber (freshFiber child (ChildOf owner))) (registry a) found)
      (cong not (emptyDeclarationNoOverlap scanKey (componentProvisions moving) (componentProvisions child)
        (noDeclarations empty)))))) later
  where
    0 scan : List (Binding name (FiberAt name key value world error)) -> Bool
    scan = provisionsDisjointFrom @{scanKey} {name} {key} {world} {error} {value} (componentProvisions moving)

    0 rowsAfter : bindings (registry b) = deleteEntries @{ne} chosen (bindings (registry a))
    rowsAfter = cong snapshotBindings (nativeActionShapeSnapshot b actual (nativeRemoveShape ne ke chosen a b ORemoveTag actual))

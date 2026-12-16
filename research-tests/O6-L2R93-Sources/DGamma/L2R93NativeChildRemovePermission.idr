module DGamma.L2R93NativeChildRemovePermission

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
import DGamma.L2R93EmptyChildPayload
import DGamma.L2R93EmptyDeclarationNoOverlap

%default total
%unbound_implicits off

||| Backwards along the actual deletion of the observed retired child row.
export
0 nativeChildRemovePermission : (ne : DecEq Nat) -> (ke, scanKey : DecEq Bool) ->
  (moving, child : Component Bool (\_ => Unit) Unit String) -> (a, b : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 empty : EmptyChildPayload child) ->
  (0 found : lookupFiber @{ne} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    5 (registry a) = Just (retireFiber (freshFiber child (ChildOf 2)))) ->
  (0 actual : checkedApplyAction @{ne} @{ke} (ORemove 5) a = Just (ORemoveTag, b)) ->
  (0 later : rootDeclaredProvisionsFree Nat Bool Unit String (\_ => Unit) scanKey moving b = True) ->
  rootDeclaredProvisionsFree Nat Bool Unit String (\_ => Unit) scanKey moving a = True
nativeChildRemovePermission ne ke scanKey moving child a b empty found actual later =
  trans (sym (trans (cong scan rowsAfter)
    (deleteKeepsProvisionScan ne scanKey 5 (componentProvisions moving)
      (retireFiber (freshFiber child (ChildOf 2))) (bindings (registry a))
      (lookupFiberEntries ne 5 (retireFiber (freshFiber child (ChildOf 2))) (registry a) found)
      (cong not (emptyDeclarationNoOverlap scanKey (componentProvisions moving) (componentProvisions child)
        (noChildDeclarations empty)))))) later
  where
    0 scan : List (Binding Nat (FiberAt Nat Bool (\_ => Unit) Unit String)) -> Bool
    scan = provisionsDisjointFrom @{scanKey} {name = Nat} {key = Bool} {world = Unit} {error = String}
      {value = \_ => Unit} (componentProvisions moving)

    0 rowsAfter : bindings (registry b) = deleteEntries @{ne} 5 (bindings (registry a))
    rowsAfter = cong snapshotBindings (nativeActionShapeSnapshot b actual (nativeRemoveShape ne ke 5 a b ORemoveTag actual))

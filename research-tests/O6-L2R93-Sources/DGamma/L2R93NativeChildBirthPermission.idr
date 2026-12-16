module DGamma.L2R93NativeChildBirthPermission

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R93EmptyChildPayload
import DGamma.L2R93EmptyDeclarationNoOverlap
import DGamma.L2R93CheckedChildBirthSnapshot

%default total
%unbound_implicits off

export
0 nativeChildBirthPermission : (ne : DecEq Nat) -> (ke, scanKey : DecEq Bool) ->
  (moving, child : Component Bool (\_ => Unit) Unit String) -> (a, b : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 empty : EmptyChildPayload child) ->
  (0 actual : checkedApplyAction @{ne} @{ke} (OInsert 5 (ChildOf 2) child) a = Just (OInsertTag, b)) ->
  (0 later : rootDeclaredProvisionsFree Nat Bool Unit String (\_ => Unit) scanKey moving b = True) ->
  rootDeclaredProvisionsFree Nat Bool Unit String (\_ => Unit) scanKey moving a = True
nativeChildBirthPermission ne ke scanKey moving child a b empty actual later =
  trans (sym (trans (cong scan (cong snapshotBindings (checkedChildBirthSnapshot ne ke child a b actual)))
    (cong (\safe => safe && scan (bindings (registry a))) (cong not
      (emptyDeclarationNoOverlap scanKey (componentProvisions moving) (componentProvisions child) (noChildDeclarations empty)))))) later
  where
    0 scan : List (Binding Nat (FiberAt Nat Bool (\_ => Unit) Unit String)) -> Bool
    scan = provisionsDisjointFrom @{scanKey} {name = Nat} {key = Bool} {world = Unit} {error = String}
      {value = \_ => Unit} (componentProvisions moving)

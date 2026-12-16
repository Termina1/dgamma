module DGamma.L2R108BirthBack

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R108EmptyPayload
import DGamma.L2R93EmptyDeclarationNoOverlap
import DGamma.L2R108ChildInsertSnapshot

%default total
%unbound_implicits off

export
0 nativeChildBirthPermission : {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) -> (ke, scanKey : DecEq key) -> (owner, chosen : name) ->
  (moving, child : Component key value world error) -> (a, b : SystemState name key value world error) ->
  (0 empty : EmptyPayload child) ->
  (0 actual : checkedApplyAction @{ne} @{ke} (OInsert chosen (ChildOf owner) child) a = Just (OInsertTag, b)) ->
  (0 later : rootDeclaredProvisionsFree name key world error value scanKey moving b = True) ->
  rootDeclaredProvisionsFree name key world error value scanKey moving a = True
nativeChildBirthPermission {name} {key} {world} {error} {value} ne ke scanKey owner chosen moving child a b empty actual later =
  trans (sym (trans (cong scan (cong snapshotBindings (checkedChildBirthSnapshot ne ke owner chosen child a b actual)))
    (cong (\safe => safe && scan (bindings (registry a))) (cong not
      (emptyDeclarationNoOverlap scanKey (componentProvisions moving) (componentProvisions child) (noDeclarations empty)))))) later
  where
    0 scan : List (Binding name (FiberAt name key value world error)) -> Bool
    scan = provisionsDisjointFrom @{scanKey} {name} {key} {world} {error} {value} (componentProvisions moving)

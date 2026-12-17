module DGamma.L2R108BeginObservations

import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4DeletionSelectedForeignLifecycleBegin
import DGamma.CP4RuntimeBindings
import DGamma.L2R15OperationSnapshots
import DGamma.L2R85CheckedBeginOwner
import DGamma.L2R86ProvisionBeforeWrite

%default total
%unbound_implicits off

||| One inversion gives the exact reached owner row and pulls the scanner's
||| provision permission back from that same native replacement.
export
0 nativeBeginObservations : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke, scanKey : DecEq key) -> (owner : name) ->
  (moving : Component key value world error) -> (a, b : SystemState name key value world error) ->
  (0 actual : checkedApplyAction @{ne} @{ke} (LBegin owner) a = Just (LBeginTag, b)) ->
  (opened : Fiber name key value world error **
    (lookupFiber @{ne} {name} {key} {world} {error} {value} owner (registry b) = Just opened,
     (0 later : rootDeclaredProvisionsFree name key world error value scanKey moving b = True) ->
       rootDeclaredProvisionsFree name key world error value scanKey moving a = True))
nativeBeginObservations {name} {key} {world} {error} {value} ne ke scanKey owner moving (MkSystemState ambient cells) b actual =
  case checkedBeginOwner ne ke owner (MkSystemState ambient cells) b actual of
    (oldRow ** found) => case foreignBeginPlanView ne ke owner ambient cells oldRow found LBeginTag b
      (checkedActionProjects ne ke (LBegin owner) (MkSystemState ambient cells) b LBeginTag actual) of
      MkForeignBeginPlanView {component} {parent} {table} view ownerShape _ _ reached =>
        observations oldRow found (MkFiber component parent False table (Inactive Nothing))
          (MkFiber component parent False table (Reloading (componentProgram component) id view)) ownerShape Refl reached
  where
    0 observations : (installed : Fiber name key value world error) ->
      (0 found : lookupFiber @{ne} owner cells = Just installed) ->
      (old, next : Fiber name key value world error) -> (0 shape : installed = old) ->
      (0 sameDecl : componentProvisions (fiberComponent old) = componentProvisions (fiberComponent next)) ->
      (0 reached : MkSystemState ambient (replaceBinding @{ne} owner next cells) = b) ->
      (opened : Fiber name key value world error **
        (lookupFiber @{ne} owner (registry b) = Just opened,
         (0 later : rootDeclaredProvisionsFree name key world error value scanKey moving b = True) ->
           rootDeclaredProvisionsFree name key world error value scanKey moving (MkSystemState ambient cells) = True))
    observations installed found old next shape sameDecl reached =
      (next ** (replace {p = \state => lookupFiber @{ne} owner (registry state) = Just next} reached
        (lookupReplacedFiber @{ne} owner installed next cells found),
        provisionBeforeWrite ne scanKey owner (componentProvisions moving) old next (MkSystemState ambient cells) b
          (trans found (cong Just shape)) sameDecl
          (cong snapshotBindings (trans (cong runtimeSnapshot (sym reached)) (nativeReplaceSnapshot ne owner next ambient cells)))))

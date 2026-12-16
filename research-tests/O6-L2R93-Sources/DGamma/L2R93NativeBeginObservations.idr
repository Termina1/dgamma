module DGamma.L2R93NativeBeginObservations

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
0 nativeBeginObservations : (ne : DecEq Nat) -> (ke, scanKey : DecEq Bool) ->
  (moving : Component Bool (\_ => Unit) Unit String) -> (a, b : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 actual : checkedApplyAction @{ne} @{ke} (LBegin 2) a = Just (LBeginTag, b)) ->
  (opened : Fiber Nat Bool (\_ => Unit) Unit String **
    (lookupFiber @{ne} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} 2 (registry b) = Just opened,
     (0 later : rootDeclaredProvisionsFree Nat Bool Unit String (\_ => Unit) scanKey moving b = True) ->
       rootDeclaredProvisionsFree Nat Bool Unit String (\_ => Unit) scanKey moving a = True))
nativeBeginObservations ne ke scanKey moving (MkSystemState ambient cells) b actual =
  case checkedBeginOwner ne ke 2 (MkSystemState ambient cells) b actual of
    (owner ** found) => case foreignBeginPlanView ne ke 2 ambient cells owner found LBeginTag b
      (checkedActionProjects ne ke (LBegin 2) (MkSystemState ambient cells) b LBeginTag actual) of
      MkForeignBeginPlanView {component} {parent} {table} view ownerShape _ _ reached =>
        observations owner found (MkFiber component parent False table (Inactive Nothing))
          (MkFiber component parent False table (Reloading (componentProgram component) id view)) ownerShape Refl reached
  where
    0 observations : (installed : Fiber Nat Bool (\_ => Unit) Unit String) ->
      (0 found : lookupFiber @{ne} 2 cells = Just installed) ->
      (old, next : Fiber Nat Bool (\_ => Unit) Unit String) -> (0 shape : installed = old) ->
      (0 sameDecl : componentProvisions (fiberComponent old) = componentProvisions (fiberComponent next)) ->
      (0 reached : MkSystemState ambient (replaceBinding @{ne} 2 next cells) = b) ->
      (opened : Fiber Nat Bool (\_ => Unit) Unit String **
        (lookupFiber @{ne} 2 (registry b) = Just opened,
         (0 later : rootDeclaredProvisionsFree Nat Bool Unit String (\_ => Unit) scanKey moving b = True) ->
           rootDeclaredProvisionsFree Nat Bool Unit String (\_ => Unit) scanKey moving (MkSystemState ambient cells) = True))
    observations installed found old next shape sameDecl reached =
      (next ** (replace {p = \state => lookupFiber @{ne} 2 (registry state) = Just next} reached
        (lookupReplacedFiber @{ne} 2 installed next cells found),
        provisionBeforeWrite ne scanKey 2 (componentProvisions moving) old next (MkSystemState ambient cells) b
          (trans found (cong Just shape)) sameDecl
          (cong snapshotBindings (trans (cong runtimeSnapshot (sym reached)) (nativeReplaceSnapshot ne 2 next ambient cells)))))

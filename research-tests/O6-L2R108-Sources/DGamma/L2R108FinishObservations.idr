module DGamma.L2R108FinishObservations

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R15OperationSnapshots
import DGamma.L2R71FinishPlan
import DGamma.L2R71NativeFinishPlan
import DGamma.L2R86ProvisionBeforeWrite

%default total
%unbound_implicits off

||| Reach the actual owner row and pull provision permission back from the
||| same checked Finish, including the actual effect result in the nonempty case.
export
0 nativeFinishObservations : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke, scanKey : DecEq key) -> (owner : name) ->
  (moving : Component key value world error) -> (a, b : SystemState name key value world error) ->
  (row : Fiber name key value world error) -> (0 read : lookupFiber @{ne} {name} {key} {world} {error} {value} owner (registry a) = Just row) ->
  (0 actual : checkedApplyAction @{ne} @{ke} (LAdvance owner) a = Just (LFinishTag, b)) ->
  (finished : Fiber name key value world error **
    (lookupFiber @{ne} {name} {key} {world} {error} {value} owner (registry b) = Just finished,
      (0 later : rootDeclaredProvisionsFree name key world error value scanKey moving b = True) ->
        rootDeclaredProvisionsFree name key world error value scanKey moving a = True))
nativeFinishObservations {name} {key} {world} {error} {value} ne ke scanKey owner moving (MkSystemState ambient cells) b row read actual =
  consume (nativeFinishPlan ne ke owner ambient cells row b read actual) read
  where
    0 observe : (old, next : Fiber name key value world error) -> (worldAfter : world) ->
      (0 seen : lookupFiber @{ne} {name} {key} {world} {error} {value} owner cells = Just old) ->
      (0 sameDecl : componentProvisions (fiberComponent old) = componentProvisions (fiberComponent next)) ->
      (0 reached : b = MkSystemState worldAfter (replaceBinding @{ne} owner next cells)) ->
      (finished : Fiber name key value world error **
        (lookupFiber @{ne} {name} {key} {world} {error} {value} owner (registry b) = Just finished,
         (0 later : rootDeclaredProvisionsFree name key world error value scanKey moving b = True) ->
           rootDeclaredProvisionsFree name key world error value scanKey moving (MkSystemState ambient cells) = True))
    observe old next worldAfter seen sameDecl reached =
      (next ** (replace {p = \state => lookupFiber @{ne} owner (registry state) = Just next} (sym reached)
        (lookupReplacedFiber @{ne} owner old next cells seen),
        provisionBeforeWrite ne scanKey owner (componentProvisions moving) old next (MkSystemState ambient cells) b
          seen sameDecl (cong snapshotBindings (trans (cong runtimeSnapshot reached) (nativeReplaceSnapshot ne owner next worldAfter cells)))))

    0 consume : {0 installed : Fiber name key value world error} -> (0 plan : FinishPlan ne ke owner ambient cells installed b) ->
      (0 found : lookupFiber @{ne} {name} {key} {world} {error} {value} owner cells = Just installed) ->
      (finished : Fiber name key value world error **
        (lookupFiber @{ne} {name} {key} {world} {error} {value} owner (registry b) = Just finished,
         (0 later : rootDeclaredProvisionsFree name key world error value scanKey moving b = True) ->
           rootDeclaredProvisionsFree name key world error value scanKey moving (MkSystemState ambient cells) = True))
    consume (EmptyFinishPlan {comp} {parent} {flag} {table} {acc} view _ reached) found =
      observe (MkFiber comp parent flag table (Reloading [] acc view)) (MkFiber comp parent flag table (Active acc view))
        ambient found Refl reached
    consume (EffectFinishPlan {comp} {parent} {flag} {table} {acc} step view _ result undo _ _ _ reached) found =
      observe (MkFiber comp parent flag table (Reloading [step] acc view))
        (MkFiber comp parent flag (localTable result) (Active (pushLocalUndo @{ke} (componentProvisions comp) acc undo) view))
        (localWorld result) found Refl reached

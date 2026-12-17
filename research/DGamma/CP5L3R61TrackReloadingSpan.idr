module DGamma.CP5L3R61TrackReloadingSpan

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R48CheckedForeignLookup
import DGamma.CP5L3R48CheckedRetireLookup
import DGamma.CP5L3R48ClassifyInstalledAction
import DGamma.CP5L3R48InstalledAction
import DGamma.CP5L3R48DivertUnloads
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R48StageYield
import DGamma.CP5L3R61ReadIterBeforeReload
import DGamma.CP5L3R61NoUnloadingBeforeReload
import DGamma.Metatheory
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Track the actual selected Reloading row to a later Reloading cut in
||| this installed run. The same component, parent and view are *derived*
||| at the endpoint, retaining the native push after every accepted Iter.
public export
0 l3r61TrackReloadingSpan :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, finalState : SystemState name key value world error} -> {tape : Transitions first finalState} ->
  InstalledTrace name key world error value nameEq keyEq actor tape ->
  (component : Component key value world error) -> (parent : Parent name) -> (bit : Bool) ->
  (table : OwnedTable key value (componentProvisions component)) ->
  (undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) ->
  (view : View name (dependencies (componentDependencies component))) ->
  (remaining : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))) ->
  (0 found : lookupFiber @{nameEq} actor (registry first) = Just (MkFiber component parent bit table (Reloading remaining undo view))) ->
  (0 endReloads : reloadingAt @{nameEq} actor finalState = True) ->
  (endBit : Bool ** endTable : OwnedTable key value (componentProvisions component) **
   endUndo : (LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) **
   endProgram : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)) **
   lookupFiber @{nameEq} actor (registry finalState) = Just (MkFiber component parent endBit endTable (Reloading endProgram endUndo view)))
l3r61TrackReloadingSpan _ _ _ (InstalledEnd _) _ _ bit table undo _ remaining found _ =
  (bit ** table ** undo ** remaining ** found)
l3r61TrackReloadingSpan {name} {key} {world} {error} {value} nameEq keyEq actor
    (InstalledStep {first} {middle} action tag checked _ source later)
    component parent bit table undo view remaining found endReloads =
  case l3r48ClassifyInstalledAction nameEq keyEq actor first middle action tag checked source (installedTraceStart later) of
    L3R48Foreign apart => l3r61TrackReloadingSpan nameEq keyEq actor later component parent bit table undo view remaining
      (trans (l3r48CheckedForeignLookup nameEq keyEq actor first middle action tag checked apart) found) endReloads
    L3R48Retire => l3r61TrackReloadingSpan nameEq keyEq actor later component parent True table undo view remaining
      (l3r48CheckedRetireLookup nameEq keyEq actor first middle tag (MkFiber component parent bit table (Reloading remaining undo view)) found checked) endReloads
    L3R48Divert => void (l3r61NoUnloadingBeforeReload nameEq keyEq actor later endReloads
      (l3r48DivertUnloads nameEq keyEq actor first middle tag checked))
    L3R48Leave => void (nothingIsNotJust (trans (sym (the (applyAction @{nameEq} @{keyEq} (LLeave actor) first = Nothing)
      (rewrite found in Refl))) (checkedActionProjects nameEq keyEq (LLeave actor) first middle tag checked)))
    L3R48Advance =>
      case l3r61ReadIterBeforeReload nameEq keyEq actor tag checked later endReloads component parent bit table undo view remaining found of
        (_ ** rest ** native ** (_, _, resumes)) => l3r61TrackReloadingSpan nameEq keyEq actor later component parent bit
          (localTable (stageAfter (nativeEvaluation native))) (pushLocalUndo @{keyEq} (componentProvisions component) undo
            (stageInverse (nativeEvaluation native))) view rest resumes endReloads

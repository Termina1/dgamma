module DGamma.CP5L3R61NoActiveBeforeReload

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R48CheckedForeignLookup
import DGamma.CP5L3R48CheckedRetireLookup
import DGamma.CP5L3R48ClassifyInstalledAction
import DGamma.CP5L3R48InstalledAction
import DGamma.CP5L3R48LeaveUnloads
import DGamma.CP5L3R61NoUnloadingBeforeReload
import DGamma.Metatheory
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| After a genuine Finish, a continuously installed actor cannot be
||| Reloading at a later actual cut. Its own Leave enters Unloading;
||| foreign transitions and the own Retire preserve its Active phase.
public export
0 l3r61NoActiveBeforeReload :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, finalState : SystemState name key value world error} ->
  {tape : Transitions first finalState} ->
  InstalledTrace name key world error value nameEq keyEq actor tape ->
  (component : Component key value world error) -> (parent : Parent name) -> (bit : Bool) ->
  (table : OwnedTable key value (componentProvisions component)) ->
  (undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) ->
  (view : View name (dependencies (componentDependencies component))) ->
  lookupFiber @{nameEq} actor (registry first) = Just (MkFiber component parent bit table (Active undo view)) ->
  reloadingAt @{nameEq} actor finalState = True -> Void
l3r61NoActiveBeforeReload nameEq keyEq actor {finalState} (InstalledEnd _) component parent bit table undo view found endReloading =
  uninhabited (trans (sym (the (reloadingAt @{nameEq} actor finalState = False) (rewrite found in Refl))) endReloading)
l3r61NoActiveBeforeReload {name} {key} {world} {error} {value} nameEq keyEq actor
    (InstalledStep {first} {middle} action tag checked _ source later)
    component parent bit table undo view found endReloading =
  case l3r48ClassifyInstalledAction nameEq keyEq actor first middle action tag checked source (installedTraceStart later) of
    L3R48Foreign distinct => l3r61NoActiveBeforeReload nameEq keyEq actor later component parent bit table undo view
      (trans (l3r48CheckedForeignLookup nameEq keyEq actor first middle action tag checked distinct) found) endReloading
    L3R48Retire => l3r61NoActiveBeforeReload nameEq keyEq actor later component parent True table undo view
      (l3r48CheckedRetireLookup nameEq keyEq actor first middle tag (MkFiber component parent bit table (Active undo view)) found checked)
      endReloading
    L3R48Advance => reject (LAdvance actor) (rewrite found in Refl) checked
    L3R48Divert => reject (LDivert actor) (rewrite found in Refl) checked
    L3R48Leave => l3r61NoUnloadingBeforeReload nameEq keyEq actor later endReloading
      (l3r48LeaveUnloads nameEq keyEq actor first middle tag checked)
  where
    0 reject : (actual : Action name key value world error) ->
      applyAction @{nameEq} @{keyEq} actual first = Nothing ->
      checkedApplyAction @{nameEq} @{keyEq} actual first = Just (tag, middle) ->
      Void
    reject actual absent paid = void (nothingIsNotJust
      (trans (sym absent) (checkedActionProjects nameEq keyEq actual first middle tag paid)))

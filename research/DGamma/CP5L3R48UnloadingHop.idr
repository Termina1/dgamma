module DGamma.CP5L3R48UnloadingHop

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R48CheckedForeignLookup
import DGamma.CP5L3R48CheckedRetireLookup
import DGamma.CP5L3R48ClassifyInstalledAction
import DGamma.CP5L3R48InstalledAction
import DGamma.Metatheory
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Once Unloading, a continuously installed actor cannot execute any
||| lifecycle edge. Foreign edges frame its row; Retire changes only the bit.
public export
0 l3r48UnloadingHop :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  (before, afterState : SystemState name key value world error) ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  checkedApplyAction @{nameEq} @{keyEq} action before = Just (tag, afterState) ->
  installedAt @{nameEq} actor before = True -> installedAt @{nameEq} actor afterState = True ->
  (component : Component key value world error) -> (parent : Parent name) -> (bit : Bool) ->
  (table : OwnedTable key value (componentProvisions component)) ->
  (undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) ->
  (view : View name (dependencies (componentDependencies component))) -> (outcome : Maybe error) ->
  lookupFiber @{nameEq} actor (registry before) = Just (MkFiber component parent bit table (Unloading undo view outcome)) ->
  (nextBit : Bool ** lookupFiber @{nameEq} actor (registry afterState) =
    Just (MkFiber component parent nextBit table (Unloading undo view outcome)))
l3r48UnloadingHop {name} {key} {world} {error} {value} nameEq keyEq actor before afterState
    action tag checked source destination component parent bit table undo view outcome found =
  case l3r48ClassifyInstalledAction nameEq keyEq actor before afterState action tag checked source destination of
    L3R48Foreign distinct => (bit ** trans
      (l3r48CheckedForeignLookup nameEq keyEq actor before afterState action tag checked distinct) found)
    L3R48Retire => (True ** l3r48CheckedRetireLookup nameEq keyEq actor before afterState tag
      (MkFiber component parent bit table (Unloading undo view outcome)) found checked)
    L3R48Advance => reject (LAdvance actor) (rewrite found in Refl) checked
    L3R48Divert => reject (LDivert actor) (rewrite found in Refl) checked
    L3R48Leave => reject (LLeave actor) (rewrite found in Refl) checked
  where
    0 reject : (actual : Action name key value world error) ->
      applyAction @{nameEq} @{keyEq} actual before = Nothing ->
      checkedApplyAction @{nameEq} @{keyEq} actual before = Just (tag, afterState) ->
      (nextBit : Bool ** lookupFiber @{nameEq} actor (registry afterState) =
        Just (MkFiber component parent nextBit table (Unloading undo view outcome)))
    reject actual absent paid = void (nothingIsNotJust
      (trans (sym absent) (checkedActionProjects nameEq keyEq actual before afterState tag paid)))

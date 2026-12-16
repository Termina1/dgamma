module DGamma.CP5L3R48ClassifyInstalledAction

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionRetainedAction
import DGamma.CP4ParentSafety
import DGamma.CP5L3R48InstalledAction
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Inspect the actual aligned Fired action against installation at both
||| ends. Selected Begin/Unload and selected Insert/Remove are impossible.
public export
0 l3r48ClassifyInstalledAction :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected : name) ->
  (before, afterState : SystemState name key value world error) ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  checkedApplyAction @{nameEq} @{keyEq} action before = Just (tag, afterState) ->
  installedAt @{nameEq} selected before = True -> installedAt @{nameEq} selected afterState = True ->
  L3R48InstalledAction selected action
l3r48ClassifyInstalledAction {name} {key} {world} {error} {value}
    nameEq keyEq selected before afterState action tag checked source destination =
  case decEq @{nameEq} selected (actionOwner action) of
    No distinct => L3R48Foreign distinct
    Yes same => own action same checked
  where
    0 own : (native : Action name key value world error) -> selected = actionOwner native ->
      checkedApplyAction @{nameEq} @{keyEq} native before = Just (tag, afterState) ->
      L3R48InstalledAction selected native
    own (OInsert actor parent component) same actual = case same of
      Refl => void (uninhabited (trans (sym (installedAtMissing nameEq selected before
        (lookupFiber @{nameEq} selected (registry before)) Refl
        (successfulInsertAbsent nameEq keyEq selected parent component before afterState tag
          (checkedActionProjects nameEq keyEq (OInsert selected parent component) before afterState tag actual)))) source))
    own (ORemove actor) same actual = case same of
      Refl => void (uninhabited (trans (sym (installedAtMissing nameEq selected afterState
        (lookupFiber @{nameEq} selected (registry afterState)) Refl
        (removeTargetIsAbsent nameEq keyEq selected before afterState tag
          (checkedActionProjects nameEq keyEq (ORemove selected) before afterState tag actual)))) destination))
    own (LBegin actor) same actual = case same of
      Refl => case lBeginBoundary nameEq keyEq selected before afterState tag actual of
        (_, absent, _) => void (uninhabited (trans (sym absent) source))
    own (LUnload actor) same actual = case same of
      Refl => case lUnloadBoundary nameEq keyEq selected before afterState tag
          (checkedActionProjects nameEq keyEq (LUnload selected) before afterState tag actual) of
        (_, _, absent) => void (uninhabited (trans (sym absent) destination))
    own (ORetire actor) same _ = case same of Refl => L3R48Retire
    own (LAdvance actor) same _ = case same of Refl => L3R48Advance
    own (LDivert actor) same _ = case same of Refl => L3R48Divert
    own (LLeave actor) same _ = case same of Refl => L3R48Leave

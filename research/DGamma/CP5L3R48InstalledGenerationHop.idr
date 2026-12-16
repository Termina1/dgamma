module DGamma.CP5L3R48InstalledGenerationHop

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionInactiveInvariant
import DGamma.CP4DeletionRetainedAction
import DGamma.CP4ParentSafety
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Only a selected insertion or removal can edit its scanner entry. The
||| former has an absent source; the latter has an absent destination.
public export
0 l3r48InstalledGenerationHop :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected : name) ->
  (ordinal : Nat) -> (live : GenerationEnvironment name) ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  (before, afterState : SystemState name key value world error) ->
  checkedApplyAction @{nameEq} @{keyEq} action before = Just (tag, afterState) ->
  installedAt @{nameEq} selected before = True -> installedAt @{nameEq} selected afterState = True ->
  lookupCurrentGeneration @{nameEq} selected (advanceGenerationEnvironment @{nameEq} ordinal action live) =
    lookupCurrentGeneration @{nameEq} selected live
l3r48InstalledGenerationHop nameEq keyEq selected ordinal live (OInsert actor parent component) tag before afterState checked installedBefore _ =
  case decEq @{nameEq} selected actor of
    No foreignActor => lookupAdvanceGenerationOther nameEq ordinal (OInsert actor parent component) selected foreignActor live
    Yes same => case same of
      Refl => void (uninhabited (trans (sym (installedAtMissing nameEq selected before
        (lookupFiber @{nameEq} selected (registry before)) Refl
        (successfulInsertAbsent nameEq keyEq selected parent component before afterState tag
          (checkedActionProjects nameEq keyEq (OInsert selected parent component) before afterState tag checked)))) installedBefore))
l3r48InstalledGenerationHop {key} {world} {error} {value} nameEq keyEq selected ordinal live (ORemove actor) tag before afterState checked _ installedAfter =
  case decEq @{nameEq} selected actor of
    No foreignActor => lookupAdvanceGenerationOther {key} {world} {error} {value} nameEq ordinal (ORemove actor) selected foreignActor live
    Yes same => case same of
      Refl => void (uninhabited (trans (sym (installedAtMissing nameEq selected afterState
        (lookupFiber @{nameEq} selected (registry afterState)) Refl
        (removeTargetIsAbsent nameEq keyEq selected before afterState tag
          (checkedActionProjects nameEq keyEq (ORemove selected) before afterState tag checked)))) installedAfter))
l3r48InstalledGenerationHop _ _ _ _ _ (ORetire _) _ _ _ _ _ _ = Refl
l3r48InstalledGenerationHop _ _ _ _ _ (LBegin _) _ _ _ _ _ _ = Refl
l3r48InstalledGenerationHop _ _ _ _ _ (LAdvance _) _ _ _ _ _ _ = Refl
l3r48InstalledGenerationHop _ _ _ _ _ (LDivert _) _ _ _ _ _ _ = Refl
l3r48InstalledGenerationHop _ _ _ _ _ (LLeave _) _ _ _ _ _ _ = Refl
l3r48InstalledGenerationHop _ _ _ _ _ (LUnload _) _ _ _ _ _ _ = Refl

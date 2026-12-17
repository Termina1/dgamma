module DGamma.CP5L3R64NeutralOwnerProgram

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionRetainedAction
import DGamma.CP4DeletionSelectedForeignLifecycleDivert
import DGamma.CP4DeletionSelectedForeignLifecycleLeave
import DGamma.CP4ParentSafety
import DGamma.CP5L3R60NeutralCheck
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R64BeginProgram
import DGamma.CP5L3R64NeutralAdvanceProgram
import DGamma.CP5L3R64OffProgram
import DGamma.CP5L3R64ProgramRow
import DGamma.CP5L3R64RetireProgram
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow a neutral edge on its own actor. Native Insert/Remove stay
||| uninstalled; Divert/Leave enter Unloading; Unload is never neutral.
public export
0 l3r64NeutralOwnerProgram :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (before, afterState : SystemState name key value world error) ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  (0 checked : checkedApplyAction @{nameEq} @{keyEq} action before = Just (tag, afterState)) ->
  (0 neutral : l3r60NeutralCheck (Fired {before} {afterState} nameEq keyEq action tag checked) = True) ->
  {selected : List (L3R61Forward whole)} ->
  l3r64ProgramRow nameEq keyEq (actionOwner action) selected (lookupFiber @{nameEq} (actionOwner action) (registry before)) ->
  l3r64ProgramRow nameEq keyEq (actionOwner action) selected (lookupFiber @{nameEq} (actionOwner action) (registry afterState))
l3r64NeutralOwnerProgram nameEq keyEq before afterState (LBegin actor) tag checked _ prior =
  l3r64BeginProgram nameEq keyEq actor before afterState tag checked prior
l3r64NeutralOwnerProgram nameEq keyEq before afterState (ORetire actor) tag checked _ prior =
  l3r64RetireProgram nameEq keyEq actor before afterState tag checked prior
l3r64NeutralOwnerProgram nameEq keyEq before afterState (LAdvance actor) tag checked neutral prior =
  l3r64NeutralAdvanceProgram nameEq keyEq actor before afterState tag checked neutral prior
l3r64NeutralOwnerProgram nameEq keyEq before afterState (LUnload _) tag checked neutral _ = absurd neutral
l3r64NeutralOwnerProgram nameEq keyEq before afterState (OInsert actor parent component) tag checked _ {selected} prior =
  case installationEvolutionStep nameEq keyEq actor (OInsert actor parent component) tag before afterState checked of
    RemainedUninstalled source dest => snd (l3r64OffProgram nameEq keyEq actor afterState selected dest)
      (fst (l3r64OffProgram nameEq keyEq actor before selected source) prior)
    RemainedInstalled source _ => absurd (trans (sym source)
      (installedAtMissing nameEq actor before Nothing
        (successfulInsertAbsent nameEq keyEq actor parent component before afterState tag
          (checkedActionProjects nameEq keyEq (OInsert actor parent component) before afterState tag checked)) Refl))
l3r64NeutralOwnerProgram nameEq keyEq before afterState (ORemove actor) tag checked _ {selected} prior =
  case installationEvolutionStep nameEq keyEq actor (ORemove actor) tag before afterState checked of
    RemainedUninstalled source dest => snd (l3r64OffProgram nameEq keyEq actor afterState selected dest)
      (fst (l3r64OffProgram nameEq keyEq actor before selected source) prior)
    RemainedInstalled _ dest => absurd (trans (sym dest)
      (installedAtMissing nameEq actor afterState Nothing
        (removeTargetIsAbsent nameEq keyEq actor before afterState tag
          (checkedActionProjects nameEq keyEq (ORemove actor) before afterState tag checked)) Refl))
l3r64NeutralOwnerProgram {name} {key} {world} {error} {value}
    nameEq keyEq (MkSystemState ambient rows) afterState (LDivert actor) tag checked _ {selected} _ =
  case foreignDivertPlanView nameEq keyEq actor ambient rows tag afterState
      (checkedActionProjects nameEq keyEq (LDivert actor) (MkSystemState ambient rows) afterState tag checked) of
    MkLocatedForeignDivertPlanView owner found native => case foreignDivertReplayData native of
      MkForeignDivertReplayData c p b t _ undo view _ _ _ shape =>
        replace {p = l3r64ProgramRow nameEq keyEq actor selected}
          (trans (sym (lookupReplacedFiber @{nameEq} actor owner (MkFiber c p b t (Unloading undo view Nothing)) rows found))
            (cong (\state => lookupFiber {name} {key} {world} {error} {value} @{nameEq} actor (registry state)) shape)) ()
l3r64NeutralOwnerProgram {name} {key} {world} {error} {value}
    nameEq keyEq (MkSystemState ambient rows) afterState (LLeave actor) tag checked _ {selected} _ =
  case foreignLeavePlanView nameEq keyEq actor ambient rows tag afterState
      (checkedActionProjects nameEq keyEq (LLeave actor) (MkSystemState ambient rows) afterState tag checked) of
    MkLocatedForeignLeavePlanView owner found native => case foreignLeaveReplayData native of
      MkForeignLeaveReplayData c p b t undo view _ _ _ shape =>
        replace {p = l3r64ProgramRow nameEq keyEq actor selected}
          (trans (sym (lookupReplacedFiber @{nameEq} actor owner (MkFiber c p b t (Unloading undo view Nothing)) rows found))
            (cong (\state => lookupFiber {name} {key} {world} {error} {value} @{nameEq} actor (registry state)) shape)) ()

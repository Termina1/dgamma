module DGamma.CP5L3R54InactiveOwnerStep

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionFrameCore
import DGamma.CP4DeletionFrames
import DGamma.CP4RecoveryAccumulator
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| While uninstalled, an actual own edit preserves empty entries: Insert
||| and Remove set the projection to empty, while control maps do not write
||| entries. A literal successful selected Unload requires an installed cut.
public export
0 l3r54InactiveOwnerStep :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {before, afterState : SystemState name key value world error} ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  checkedApplyAction @{nameEq} @{keyEq} action before = Just (tag, afterState) ->
  installedAt @{nameEq} (actionOwner action) before = False ->
  bindings (effectTables (projectEffectState @{nameEq} before) (actionOwner action)) = [] ->
  bindings (effectTables (projectEffectState @{nameEq} afterState) (actionOwner action)) = []
l3r54InactiveOwnerStep nameEq keyEq {before} {afterState} (OInsert owner parent component) tag checked _ _ =
  case actualTransitionEffectFrame nameEq keyEq (OInsert owner parent component) tag before afterState checked of
    MkActualEffectFrame (PartialDefined related) => trans (sym (tablesExact related owner))
      (cong bindings (effectTableAfterSetSelf nameEq owner emptyContext (projectEffectState @{nameEq} before)))
l3r54InactiveOwnerStep nameEq keyEq {before} {afterState} (ORetire owner) tag checked _ empty =
  case actualTransitionEffectFrame nameEq keyEq (ORetire owner) tag before afterState checked of
    MkActualEffectFrame (PartialDefined related) => trans (sym (tablesExact related owner)) empty
l3r54InactiveOwnerStep nameEq keyEq {before} {afterState} (ORemove owner) tag checked _ _ =
  case actualTransitionEffectFrame nameEq keyEq (ORemove owner) tag before afterState checked of
    MkActualEffectFrame (PartialDefined related) => trans (sym (tablesExact related owner))
      (cong bindings (effectTableAfterSetSelf nameEq owner emptyContext (projectEffectState @{nameEq} before)))
l3r54InactiveOwnerStep nameEq keyEq {before} {afterState} (LBegin owner) tag checked _ empty =
  case actualTransitionEffectFrame nameEq keyEq (LBegin owner) tag before afterState checked of
    MkActualEffectFrame (PartialDefined related) => trans (sym (tablesExact related owner)) empty
l3r54InactiveOwnerStep nameEq keyEq {before} {afterState} (LAdvance owner) tag checked inactive _ =
  void (uninhabited (trans (sym inactive) (lAdvanceStartsInstalled nameEq keyEq owner before afterState tag
    (checkedActionProjects nameEq keyEq (LAdvance owner) before afterState tag checked))))
l3r54InactiveOwnerStep nameEq keyEq {before} {afterState} (LDivert owner) tag checked _ empty =
  case actualTransitionEffectFrame nameEq keyEq (LDivert owner) tag before afterState checked of
    MkActualEffectFrame (PartialDefined related) => trans (sym (tablesExact related owner)) empty
l3r54InactiveOwnerStep nameEq keyEq {before} {afterState} (LLeave owner) tag checked _ empty =
  case actualTransitionEffectFrame nameEq keyEq (LLeave owner) tag before afterState checked of
    MkActualEffectFrame (PartialDefined related) => trans (sym (tablesExact related owner)) empty
l3r54InactiveOwnerStep nameEq keyEq {before} {afterState} (LUnload owner) tag checked inactive _ =
  case lUnloadBoundary nameEq keyEq owner before afterState tag
    (checkedActionProjects nameEq keyEq (LUnload owner) before afterState tag checked) of
    (_, wasInstalled, _) => void (uninhabited (trans (sym inactive) wasInstalled))

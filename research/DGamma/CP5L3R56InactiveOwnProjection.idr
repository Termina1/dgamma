module DGamma.CP5L3R56InactiveOwnProjection

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Core
import DGamma.CP3
import DGamma.CP4DeletionFrameCore
import DGamma.CP4DeletionFrames
import DGamma.CP5L3R56ClearEmptyRelated
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| While its owner is uninstalled and its table empty, a real own edge
||| is an effect-state bridge, not a foreign generator. Clear actions are
||| neutral here only because the current entries are already empty.
public export
0 l3r56InactiveOwnProjection :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {before, afterState : SystemState name key value world error} ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  (0 checked : checkedApplyAction @{nameEq} @{keyEq} action before = Just (tag, afterState)) ->
  (0 inactive : installedAt @{nameEq} (actionOwner action) before = False) ->
  (0 empty : bindings (effectTables (projectEffectState @{nameEq} before) (actionOwner action)) = []) ->
  EffectStateRelated keyEq (projectEffectState @{nameEq} before) (projectEffectState @{nameEq} afterState)
l3r56InactiveOwnProjection nameEq keyEq {before} {afterState} (OInsert owner parent component) tag checked _ empty =
  case actualTransitionEffectFrame nameEq keyEq (OInsert owner parent component) tag before afterState checked of
    MkActualEffectFrame (PartialDefined framed) => transitive (EffectStateEquivalence keyEq)
      (l3r56ClearEmptyRelated nameEq keyEq owner (projectEffectState @{nameEq} before) empty) framed
l3r56InactiveOwnProjection nameEq keyEq {before} {afterState} (ORetire owner) tag checked _ _ =
  case actualTransitionEffectFrame nameEq keyEq (ORetire owner) tag before afterState checked of
    MkActualEffectFrame (PartialDefined framed) => framed
l3r56InactiveOwnProjection nameEq keyEq {before} {afterState} (ORemove owner) tag checked _ empty =
  case actualTransitionEffectFrame nameEq keyEq (ORemove owner) tag before afterState checked of
    MkActualEffectFrame (PartialDefined framed) => transitive (EffectStateEquivalence keyEq)
      (l3r56ClearEmptyRelated nameEq keyEq owner (projectEffectState @{nameEq} before) empty) framed
l3r56InactiveOwnProjection nameEq keyEq {before} {afterState} (LBegin owner) tag checked _ _ =
  case actualTransitionEffectFrame nameEq keyEq (LBegin owner) tag before afterState checked of
    MkActualEffectFrame (PartialDefined framed) => framed
l3r56InactiveOwnProjection nameEq keyEq {before} {afterState} (LAdvance owner) tag checked inactive _ =
  void (uninhabited (trans (sym inactive) (lAdvanceStartsInstalled nameEq keyEq owner before afterState tag
    (checkedActionProjects nameEq keyEq (LAdvance owner) before afterState tag checked))))
l3r56InactiveOwnProjection nameEq keyEq {before} {afterState} (LDivert owner) tag checked _ _ =
  case actualTransitionEffectFrame nameEq keyEq (LDivert owner) tag before afterState checked of
    MkActualEffectFrame (PartialDefined framed) => framed
l3r56InactiveOwnProjection nameEq keyEq {before} {afterState} (LLeave owner) tag checked _ _ =
  case actualTransitionEffectFrame nameEq keyEq (LLeave owner) tag before afterState checked of
    MkActualEffectFrame (PartialDefined framed) => framed
l3r56InactiveOwnProjection nameEq keyEq {before} {afterState} (LUnload owner) tag checked inactive _ =
  case lUnloadBoundary nameEq keyEq owner before afterState tag
    (checkedActionProjects nameEq keyEq (LUnload owner) before afterState tag checked) of
    (_, wasInstalled, _) => void (uninhabited (trans (sym inactive) wasInstalled))

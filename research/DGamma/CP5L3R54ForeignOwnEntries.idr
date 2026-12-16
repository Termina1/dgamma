module DGamma.CP5L3R54ForeignOwnEntries

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4DeletionFrameCore
import DGamma.CP4DeletionFrames
import DGamma.CP4RecoveryForeignEffect
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Only the selected row's ordered entries are unchanged on a foreign step.
public export
0 l3r54ForeignOwnEntries :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {before, afterState : SystemState name key value world error} ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  checkedApplyAction @{nameEq} @{keyEq} action before = Just (tag, afterState) ->
  Not (actor = actionOwner action) ->
  bindings (effectTables (projectEffectState @{nameEq} before) actor) =
  bindings (effectTables (projectEffectState @{nameEq} afterState) actor)
l3r54ForeignOwnEntries {name} {key} {world} {error} {value} nameEq keyEq actor {before} {afterState}
    action tag checked distinct =
  observe (partialEffectMapFor nameEq keyEq action tag before (projectEffectState @{nameEq} before)) Refl
    (actualTransitionEffectFrame nameEq keyEq action tag before afterState checked)
  where
    0 finish : (seen : Maybe (EffectState name key value world)) ->
      partialEffectMapFor nameEq keyEq action tag before (projectEffectState @{nameEq} before) = seen ->
      PartialRelated (EffectState name key value world) (EffectStateRelated keyEq)
        seen (Just (projectEffectState @{nameEq} afterState)) ->
      bindings (effectTables (projectEffectState @{nameEq} before) actor) =
      bindings (effectTables (projectEffectState @{nameEq} afterState) actor)
    finish Nothing _ unrelated impossible
    finish (Just moved) runs (PartialDefined concrete) =
      trans (sym (partialEffectMapForForeignPreservesBindings nameEq keyEq actor action distinct tag
        before (projectEffectState @{nameEq} before) moved runs)) (tablesExact concrete actor)

    0 observe : (seen : Maybe (EffectState name key value world)) ->
      partialEffectMapFor nameEq keyEq action tag before (projectEffectState @{nameEq} before) = seen ->
      ActualEffectFrame nameEq keyEq action tag before afterState ->
      bindings (effectTables (projectEffectState @{nameEq} before) actor) =
      bindings (effectTables (projectEffectState @{nameEq} afterState) actor)
    observe seen runs (MkActualEffectFrame related) =
      finish seen runs (replace {p = \result => PartialRelated (EffectState name key value world)
        (EffectStateRelated keyEq) result (Just (projectEffectState @{nameEq} afterState))} runs related)

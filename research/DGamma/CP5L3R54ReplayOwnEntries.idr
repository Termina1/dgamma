module DGamma.CP5L3R54ReplayOwnEntries

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4RecoveryForeignEffect
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Foreign replay may change ambient and other tables. The skipped actor's
||| exact ordered dependent entries do not change, even through foreign Unload.
public export
0 l3r54ReplayOwnEntries :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {keyEq : DecEq key} -> {actor : name} ->
  {first, last : SystemState name key value world error} -> {tape : Transitions first last} ->
  {initial, final : EffectState name key value world} ->
  ForeignReplay name key world error value keyEq actor tape initial final ->
  bindings (effectTables initial actor) = bindings (effectTables final actor)
l3r54ReplayOwnEntries {actor} (ReplayDone related) = tablesExact related actor
l3r54ReplayOwnEntries (ReplayOwn _ _ later) = l3r54ReplayOwnEntries later
l3r54ReplayOwnEntries {name} {key} {world} {error} {value} {actor} {initial}
    (ReplayForeign {nextEffect} (Fired {before} {afterState} nameEq stepKeyEq action tag checked) foreignActor runs later) =
  trans (sym (partialEffectMapForForeignPreservesBindings nameEq stepKeyEq actor action
    (\same => foreignActor (trans (ownerOf action tag checked) (sym same)))
    tag before initial nextEffect runs)) (l3r54ReplayOwnEntries later)
  where
    0 ownerOf : (act : Action name key value world error) -> (rule : RuleTag) ->
      (eqn : checkedApplyAction @{nameEq} @{stepKeyEq} act before = Just (rule, afterState)) ->
      transitionActor (Fired {before} {afterState} nameEq stepKeyEq act rule eqn) = actionOwner act
    ownerOf (OInsert _ _ _) _ _ = Refl
    ownerOf (ORetire _) _ _ = Refl
    ownerOf (ORemove _) _ _ = Refl
    ownerOf (LBegin _) _ _ = Refl
    ownerOf (LAdvance _) _ _ = Refl
    ownerOf (LDivert _) _ _ = Refl
    ownerOf (LLeave _) _ _ = Refl
    ownerOf (LUnload _) _ _ = Refl

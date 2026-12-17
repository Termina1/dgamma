module DGamma.CP5L3R58EmptyFinishProjection

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4DeletionFrameCore
import DGamma.CP4DeletionFrames
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| A genuinely checked empty Finish is an effect bridge. There is no
||| callback, no yielded inverse and no synthetic program position.
public export
0 l3r58EmptyFinishProjection :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {before, afterState : SystemState name key value world error} ->
  {component : Component key value world error} -> {parent : Parent name} -> {bit : Bool} ->
  {table : OwnedTable key value (componentProvisions component)} ->
  {undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {view : View name (dependencies (componentDependencies component))} ->
  (0 checked : checkedApplyAction @{nameEq} @{keyEq} (LAdvance actor) before = Just (LFinishTag, afterState)) ->
  (0 source : lookupFiber @{nameEq} actor (registry before) = Just (MkFiber component parent bit table (Reloading [] undo view))) ->
  EffectStateRelated keyEq (projectEffectState @{nameEq} before) (projectEffectState @{nameEq} afterState)
l3r58EmptyFinishProjection {name} {key} {world} {error} {value} nameEq keyEq actor
    {before = MkSystemState ambient fibers} {afterState} checked source =
  case actualTransitionEffectFrame nameEq keyEq (LAdvance actor) LFinishTag (MkSystemState ambient fibers) afterState checked of
    MkActualEffectFrame related =>
      case replace {p = \seen => PartialRelated (EffectState name key value world) (EffectStateRelated keyEq)
          seen (Just (projectEffectState @{nameEq} afterState))} identityMap related of
        PartialDefined exactFrame => exactFrame
  where
    0 identityMap : partialEffectMapFor nameEq keyEq (LAdvance actor) LFinishTag
      (the (SystemState name key value world error) (MkSystemState ambient fibers))
      (projectEffectState @{nameEq} (the (SystemState name key value world error) (MkSystemState ambient fibers))) =
      Just (projectEffectState @{nameEq} (the (SystemState name key value world error) (MkSystemState ambient fibers)))
    identityMap = rewrite source in Refl

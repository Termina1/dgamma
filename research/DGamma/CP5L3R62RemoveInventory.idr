module DGamma.CP5L3R62RemoveInventory

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionSelectedDeletedOrchestration
import DGamma.CP4ParentSafety
import DGamma.CP5L3R56InactiveOwnProjection
import DGamma.CP5L3R60NeutralCheck
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R62CarryOff
import DGamma.CP5L3R62FrameInventory
import DGamma.CP5L3R62InactivePrefixEntries
import DGamma.CP5L3R62Inventory
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| A present, inactive Remove source is not assumed to be empty. Derive
||| its empty effect row by checked recovery on the actual physical prefix.
public export
0 l3r62RemoveInventory :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, before, afterState, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (physical : Transitions first before) -> {letters : List (L3R61Forward whole)} ->
  (tag : RuleTag) -> (0 checked : checkedApplyAction @{nameEq} @{keyEq} (ORemove actor) before = Just (tag, afterState)) ->
  (0 remaining : Transitions afterState last) ->
  (0 split : appendTransitions physical (MoreTransitions (Fired nameEq keyEq (ORemove actor) tag checked) remaining) = whole) ->
  (0 empty : bindings (registry first) = []) -> AlignedTransitions name key world error value nameEq keyEq whole ->
  TraceIndependent name key world error value keyEq whole ->
  L3R62Inventory nameEq keyEq whole physical letters ->
  L3R62Inventory nameEq keyEq whole
    (appendTransitions physical (MoreTransitions (Fired nameEq keyEq (ORemove actor) tag checked) NoTransitions)) letters
l3r62RemoveInventory {name} {key} {world} {error} {value} nameEq keyEq actor
    {before = MkSystemState ambient rows} {afterState} physical tag checked remaining split empty aligned independent previous =
  case removeSourceView nameEq keyEq actor ambient rows tag afterState raw of
    MkRemoveSourceView fiber found guard _ => frame (trans
      (installedAtFound nameEq actor (MkSystemState ambient rows) fiber found)
      (inactiveLife (fiberLifecycle fiber) (middleTrue (retired fiber) (isInactive (fiberLifecycle fiber))
        (not (hasChild @{nameEq} {name} {key} {world} {error} {value} actor rows)) guard)))
  where
    0 raw : applyAction {name} {key} {world} {error} {value} @{nameEq} @{keyEq} (ORemove actor) (MkSystemState ambient rows) = Just (tag, afterState)
    raw = checkedActionProjects nameEq keyEq (ORemove actor) (MkSystemState ambient rows) afterState tag checked

    0 middleTrue : (outer, middle, last : Bool) -> (outer && middle && last) = True -> middle = True
    middleTrue False _ _ Refl impossible
    middleTrue True False _ Refl impossible
    middleTrue True True _ _ = Refl

    0 inactiveLife : {deps : List key} -> {provision : CoeffectSpec key} ->
      (life : Lifecycle key value world error name deps provision) -> isInactive life = True -> installed life = False
    inactiveLife (Inactive _) _ = Refl
    inactiveLife (Reloading _ _ _) Refl impossible
    inactiveLife (Active _ _) Refl impossible
    inactiveLife (Unloading _ _ _) Refl impossible

    0 frame : (0 inactive : installedAt @{nameEq} actor (the (SystemState name key value world error) (MkSystemState ambient rows)) = False) ->
      L3R62Inventory nameEq keyEq whole
        (appendTransitions physical (MoreTransitions (Fired nameEq keyEq (ORemove actor) tag checked) NoTransitions)) letters
    frame inactive = l3r62FrameInventory nameEq keyEq physical (ORemove actor) tag checked remaining split Refl
      (l3r56InactiveOwnProjection nameEq keyEq (ORemove actor) tag checked inactive
        (l3r62InactivePrefixEntries nameEq keyEq actor physical (MoreTransitions (Fired nameEq keyEq (ORemove actor) tag checked) remaining)
          split empty aligned independent inactive))
      (l3r62CarryOff nameEq keyEq actor (ORemove actor) tag checked inactive
        (installedAtMissing nameEq actor afterState Nothing (removeTargetIsAbsent nameEq keyEq actor
          (MkSystemState ambient rows) afterState tag raw) Refl)) previous

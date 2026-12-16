module DGamma.CP5L3R62InsertInventory

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionRetainedAction
import DGamma.CP5L3R56InactiveOwnProjection
import DGamma.CP5L3R60NeutralCheck
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R62CarryOff
import DGamma.CP5L3R62FrameInventory
import DGamma.CP5L3R62Inventory
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Insert (root or child) clears only an actually absent owner's effect
||| row. Its fresh fiber is uninstalled and selects no retained letter.
public export
0 l3r62InsertInventory :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  (parent : Parent name) -> (component : Component key value world error) ->
  {first, before, afterState, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (physical : Transitions first before) -> {letters : List (L3R61Forward whole)} ->
  (tag : RuleTag) -> (0 checked : checkedApplyAction @{nameEq} @{keyEq} (OInsert actor parent component) before = Just (tag, afterState)) ->
  (0 remaining : Transitions afterState last) ->
  (0 split : appendTransitions physical (MoreTransitions (Fired nameEq keyEq (OInsert actor parent component) tag checked) remaining) = whole) ->
  L3R62Inventory nameEq keyEq whole physical letters ->
  L3R62Inventory nameEq keyEq whole
    (appendTransitions physical (MoreTransitions (Fired nameEq keyEq (OInsert actor parent component) tag checked) NoTransitions)) letters
l3r62InsertInventory {name} {key} {world} {error} {value} nameEq keyEq actor parent component {before} {afterState} physical tag checked remaining split previous =
  l3r62FrameInventory nameEq keyEq physical (OInsert actor parent component) tag checked remaining split Refl
    (l3r56InactiveOwnProjection nameEq keyEq {before} {afterState} (OInsert actor parent component) tag checked inactive ownEmpty)
    (l3r62CarryOff nameEq keyEq actor (OInsert actor parent component) tag checked inactive
      (installedAtFound nameEq actor afterState (freshFiber component parent)
        (oInsertResultLookup nameEq keyEq actor parent component before afterState tag raw))) previous
  where
    0 raw : applyAction @{nameEq} @{keyEq} (OInsert actor parent component) before = Just (tag, afterState)
    raw = checkedActionProjects nameEq keyEq (OInsert actor parent component) before afterState tag checked

    0 absent : lookupFiber {name} {key} {world} {error} {value} @{nameEq} actor (registry before) = Nothing
    absent = successfulInsertAbsent nameEq keyEq actor parent component before afterState tag raw

    0 ownEmpty : bindings (effectTables (projectEffectState @{nameEq} before) actor) = []
    ownEmpty = rewrite absent in Refl

    0 inactive : installedAt @{nameEq} actor before = False
    inactive = installedAtMissing nameEq actor before Nothing absent Refl

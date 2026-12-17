module DGamma.CP5L3R62EmptyDivertInventory

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R60NeutralCheck
import DGamma.CP5L3R61EmptyDivertProjection
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61ReadEmptyDivertRow
import DGamma.CP5L3R62CarryRunningToUnload
import DGamma.CP5L3R62FrameInventory
import DGamma.CP5L3R62Inventory
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Integrate only the checked empty Advance to Divert. This does not
||| classify arbitrary Advance and does not append a landing letter.
public export
0 l3r62EmptyDivertInventory :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, before, afterState, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (physical : Transitions first before) -> {letters : List (L3R61Forward whole)} ->
  {component : Component key value world error} -> {parent : Parent name} -> {bit : Bool} ->
  {table : OwnedTable key value (componentProvisions component)} ->
  {undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {view : View name (dependencies (componentDependencies component))} ->
  (0 source : lookupFiber @{nameEq} actor (registry before) = Just (MkFiber component parent bit table (Reloading [] undo view))) ->
  (0 checked : checkedApplyAction @{nameEq} @{keyEq} (LAdvance actor) before = Just (LDivertTag, afterState)) ->
  (0 remaining : Transitions afterState last) ->
  (0 split : appendTransitions physical (MoreTransitions (Fired nameEq keyEq (LAdvance actor) LDivertTag checked) remaining) = whole) ->
  L3R62Inventory nameEq keyEq whole physical letters ->
  L3R62Inventory nameEq keyEq whole
    (appendTransitions physical (MoreTransitions (Fired nameEq keyEq (LAdvance actor) LDivertTag checked) NoTransitions)) letters
l3r62EmptyDivertInventory nameEq keyEq actor {before} {afterState} physical {component} {parent} {bit} {table} {undo} {view}
    source checked remaining split previous =
  l3r62FrameInventory nameEq keyEq physical (LAdvance actor) LDivertTag checked remaining split (rewrite source in Refl) related
    (l3r62CarryRunningToUnload nameEq keyEq actor (LAdvance actor) LDivertTag checked source
      (l3r61ReadEmptyDivertRow nameEq keyEq actor before afterState component parent bit table undo view source checked) related) previous
  where
    0 related : EffectStateRelated keyEq (projectEffectState @{nameEq} before) (projectEffectState @{nameEq} afterState)
    related = l3r61EmptyDivertProjection nameEq keyEq actor checked source

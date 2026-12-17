module DGamma.CP5L3R63AdvanceEmptyInventory

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R62EmptyDivertInventory
import DGamma.CP5L3R62EmptyFinishInventory
import DGamma.CP5L3R62Inventory
import DGamma.Metatheory
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow the observed target test of the actual empty Reloading row
||| straight into the matching R62 inventory lift. No letter is appended.
public export
0 l3r63AdvanceEmptyInventory :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, before, afterState, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (physical : Transitions first before) -> {letters : List (L3R61Forward whole)} ->
  (tag : RuleTag) -> (0 checked : checkedApplyAction @{nameEq} @{keyEq} (LAdvance actor) before = Just (tag, afterState)) ->
  (remaining : Transitions afterState last) ->
  (0 split : appendTransitions physical (MoreTransitions (Fired nameEq keyEq (LAdvance actor) tag checked) remaining) = whole) ->
  (component : Component key value world error) -> (parent : Parent name) -> (bit : Bool) ->
  (table : OwnedTable key value (componentProvisions component)) ->
  (undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) ->
  (view : View name (dependencies (componentDependencies component))) ->
  (0 found : lookupFiber @{nameEq} actor (registry before) = Just (MkFiber component parent bit table (Reloading [] undo view))) ->
  L3R62Inventory nameEq keyEq whole physical letters ->
  L3R62Inventory nameEq keyEq whole
    (appendTransitions physical (MoreTransitions (Fired nameEq keyEq (LAdvance actor) tag checked) NoTransitions)) letters
l3r63AdvanceEmptyInventory nameEq keyEq actor {first} {before} {afterState} {last} {whole} physical {letters} tag checked remaining split
    component parent bit table undo view found previous =
  observe (targetMatches @{nameEq} (targetFiber @{nameEq} @{keyEq}
    (MkFiber component parent bit table (Reloading [] undo view)) (registry before)) view) Refl
  where
    0 observe : (seen : Bool) -> (0 readback : targetMatches @{nameEq} (targetFiber @{nameEq} @{keyEq}
      (MkFiber component parent bit table (Reloading [] undo view)) (registry before)) view = seen) ->
      L3R62Inventory nameEq keyEq whole
        (appendTransitions physical (MoreTransitions (Fired nameEq keyEq (LAdvance actor) tag checked) NoTransitions)) letters
    observe True matches = case justInjective (trans (sym observedTag)
        (cong (map fst) (checkedActionProjects nameEq keyEq (LAdvance actor) before afterState tag checked))) of
      Refl => l3r62EmptyFinishInventory nameEq keyEq actor physical found checked remaining split previous
      where
        0 observedTag : map fst (applyAction @{nameEq} @{keyEq} (LAdvance actor) before) = Just LFinishTag
        observedTag = rewrite found in rewrite matches in Refl
    observe False misses = case justInjective (trans (sym observedTag)
        (cong (map fst) (checkedActionProjects nameEq keyEq (LAdvance actor) before afterState tag checked))) of
      Refl => l3r62EmptyDivertInventory nameEq keyEq actor physical found checked remaining split previous
      where
        0 observedTag : map fst (applyAction @{nameEq} @{keyEq} (LAdvance actor) before) = Just LDivertTag
        observedTag = rewrite found in rewrite misses in Refl

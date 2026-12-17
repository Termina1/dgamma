module DGamma.CP5L3R63StepInventory

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R62BeginInventory
import DGamma.CP5L3R62CloseInventory
import DGamma.CP5L3R62DivertInventory
import DGamma.CP5L3R62InsertInventory
import DGamma.CP5L3R62Inventory
import DGamma.CP5L3R62LeaveInventory
import DGamma.CP5L3R62RemoveInventory
import DGamma.CP5L3R62RetireInventory
import DGamma.CP5L3R63AdvanceInventory
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Integrate any one checked physical action at the same dictionaries
||| as the original's alignment. A close erases; registration and controls
||| use their own inventory lifts, not assumptions of empty installed rows.
public export
0 l3r63StepInventory :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, before, afterState, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (0 empty : bindings (registry first) = []) -> AlignedTransitions name key world error value nameEq keyEq whole ->
  TraceIndependent name key world error value keyEq whole ->
  (physical : Transitions first before) -> {letters : List (L3R61Forward whole)} ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  (0 checked : checkedApplyAction @{nameEq} @{keyEq} action before = Just (tag, afterState)) ->
  (remaining : Transitions afterState last) ->
  (0 split : appendTransitions physical (MoreTransitions (Fired nameEq keyEq action tag checked) remaining) = whole) ->
  L3R62Inventory nameEq keyEq whole physical letters ->
  (nextWord : List (L3R61Forward whole) ** L3R62Inventory nameEq keyEq whole
    (appendTransitions physical (MoreTransitions (Fired nameEq keyEq action tag checked) NoTransitions)) nextWord)
l3r63StepInventory nameEq keyEq _ _ _ physical {letters} (OInsert actor parent component) tag checked remaining split previous =
  (letters ** l3r62InsertInventory nameEq keyEq actor parent component physical tag checked remaining split previous)
l3r63StepInventory nameEq keyEq _ _ _ physical {letters} (ORetire actor) tag checked remaining split previous =
  (letters ** l3r62RetireInventory nameEq keyEq actor physical tag checked remaining split previous)
l3r63StepInventory nameEq keyEq empty aligned independent physical {letters} (ORemove actor) tag checked remaining split previous =
  (letters ** l3r62RemoveInventory nameEq keyEq actor physical tag checked remaining split empty aligned independent previous)
l3r63StepInventory nameEq keyEq {before} {afterState} _ _ _ physical {letters} (LBegin actor) tag checked remaining split previous =
  case lBeginBoundary nameEq keyEq actor before afterState tag checked of
    (rule, _, _) => case rule of
      Refl => (letters ** l3r62BeginInventory nameEq keyEq actor physical checked remaining split previous)
l3r63StepInventory nameEq keyEq _ _ _ physical (LAdvance actor) tag checked remaining split previous =
  l3r63AdvanceInventory nameEq keyEq actor physical tag checked remaining split previous
l3r63StepInventory nameEq keyEq _ _ _ physical {letters} (LDivert actor) tag checked remaining split previous =
  (letters ** l3r62DivertInventory nameEq keyEq actor physical tag checked remaining split previous)
l3r63StepInventory nameEq keyEq _ _ _ physical {letters} (LLeave actor) tag checked remaining split previous =
  (letters ** l3r62LeaveInventory nameEq keyEq actor physical tag checked remaining split previous)
l3r63StepInventory nameEq keyEq {before} {afterState} _ _ _ physical (LUnload actor) tag checked remaining split previous =
  case lUnloadBoundary nameEq keyEq actor before afterState tag
      (checkedActionProjects nameEq keyEq (LUnload actor) before afterState tag checked) of
    (rule, _, _) => case rule of
      Refl => case l3r62CloseInventory nameEq keyEq actor physical checked remaining split previous of
        (_ ** retained ** (_, current)) => (retained ** current)

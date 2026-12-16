module DGamma.CP5L3R63AdvanceInventory

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R62Inventory
import DGamma.CP5L3R63AdvanceEmptyInventory
import DGamma.CP5L3R63AdvanceNonemptyInventory
import DGamma.CP5L3R63AdvanceSource
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Extend the all-actor inventory through its actual checked Advance.
||| The literal source program decides which inventory consumer runs.
public export
0 l3r63AdvanceInventory :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, before, afterState, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (physical : Transitions first before) -> {letters : List (L3R61Forward whole)} ->
  (tag : RuleTag) -> (0 checked : checkedApplyAction @{nameEq} @{keyEq} (LAdvance actor) before = Just (tag, afterState)) ->
  (remaining : Transitions afterState last) ->
  (0 split : appendTransitions physical (MoreTransitions (Fired nameEq keyEq (LAdvance actor) tag checked) remaining) = whole) ->
  L3R62Inventory nameEq keyEq whole physical letters ->
  (nextWord : List (L3R61Forward whole) ** L3R62Inventory nameEq keyEq whole
    (appendTransitions physical (MoreTransitions (Fired nameEq keyEq (LAdvance actor) tag checked) NoTransitions)) nextWord)
l3r63AdvanceInventory nameEq keyEq actor {before} {afterState} physical {letters} tag checked remaining split previous =
  case l3r63AdvanceSource nameEq keyEq actor before afterState tag checked of
    (component ** parent ** bit ** table ** view ** [] ** undo ** found) =>
      (letters ** l3r63AdvanceEmptyInventory nameEq keyEq actor physical tag checked remaining split component parent bit table undo view found previous)
    (component ** parent ** bit ** table ** view ** (step :: rest) ** undo ** found) =>
      l3r63AdvanceNonemptyInventory nameEq keyEq actor physical tag checked remaining split component parent bit table undo view step rest found previous

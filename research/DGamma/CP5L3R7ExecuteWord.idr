module DGamma.CP5L3R7ExecuteWord

import DGamma.Calculus
import DGamma.CP5L3R7CheckedWord
import Decidable.Equality

%default total
%unbound_implicits off

||| Execute the production checked rule at each real state. A successful
||| result contains the exact action-indexed tape, not just output snapshots.
public export
l3r7ExecuteWord :
  (nameEq : DecEq Nat) -> (keyEq : DecEq Void) ->
  (first : SystemState Nat Void (const Unit) Unit Void) ->
  (word : List (Action Nat Void (const Unit) Unit Void)) ->
  Maybe (end : SystemState Nat Void (const Unit) Unit Void **
    tape : Transitions first end ** L3R7CheckedWord nameEq keyEq word tape)
l3r7ExecuteWord nameEq keyEq first [] = Just (first ** NoTransitions ** L3R7CheckedEnd)
l3r7ExecuteWord nameEq keyEq first (action :: rest) =
  observe (checkedApplyAction @{nameEq} @{keyEq} action first) Refl
  where
    observe : (observed : Maybe (RuleTag, SystemState Nat Void (const Unit) Unit Void)) ->
      (0 exact : checkedApplyAction @{nameEq} @{keyEq} action first = observed) ->
      Maybe (end : SystemState Nat Void (const Unit) Unit Void **
        tape : Transitions first end ** L3R7CheckedWord nameEq keyEq (action :: rest) tape)
    observe Nothing exact = Nothing
    observe (Just (tag, middle)) exact =
      case l3r7ExecuteWord nameEq keyEq middle rest of
        Nothing => Nothing
        Just (end ** tail ** native) => Just (end **
          MoreTransitions (Fired {before = first} {afterState = middle} nameEq keyEq action tag exact) tail **
          L3R7CheckedNext action tag exact rest tail native)

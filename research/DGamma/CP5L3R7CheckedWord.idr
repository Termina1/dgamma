module DGamma.CP5L3R7CheckedWord

import DGamma.Calculus
import Decidable.Equality

%default total
%unbound_implicits off

||| The literal candidate action word and the actual LTS tape together, with
||| every edge checked using the same two dictionaries and exact cut states.
public export
data L3R7CheckedWord :
  (nameEq : DecEq Nat) -> (keyEq : DecEq Void) ->
  {first, end : SystemState Nat Void (const Unit) Unit Void} ->
  List (Action Nat Void (const Unit) Unit Void) -> Transitions first end -> Type where
  L3R7CheckedEnd :
    {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
    {state : SystemState Nat Void (const Unit) Unit Void} ->
    L3R7CheckedWord nameEq keyEq [] (the (Transitions state state) NoTransitions)
  L3R7CheckedNext :
    {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
    {before, middle, end : SystemState Nat Void (const Unit) Unit Void} ->
    (action : Action Nat Void (const Unit) Unit Void) -> (tag : RuleTag) ->
    (0 checked : checkedApplyAction @{nameEq} @{keyEq} action before = Just (tag, middle)) ->
    (later : List (Action Nat Void (const Unit) Unit Void)) -> (tail : Transitions middle end) ->
    L3R7CheckedWord nameEq keyEq later tail ->
    L3R7CheckedWord nameEq keyEq (action :: later)
      (MoreTransitions {first = before} {middle} {finalState = end}
        (Fired {before} {afterState = middle} nameEq keyEq action tag checked) tail)

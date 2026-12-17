module DGamma.R247LocatedCheckedEquation

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Project the exact action/tag/equation from alignment at a native
||| location, using the ambient name and key dictionaries of the tape.
public export
0 r247LocatedCheckedEquation :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, end : SystemState name key value world error} -> {tape : Transitions initial end} ->
  AlignedTransitions name key world error value nameEq keyEq tape ->
  {action : Action name key value world error} -> (hit : LocatedActionOccurrence action tape) ->
  checkedApplyAction @{nameEq} @{keyEq} action (actionBeforeState hit) =
    Just (transitionTag (locatedTransition hit), actionAfterState hit)
r247LocatedCheckedEquation {name} {key} {world} {error} {value} nameEq keyEq aligned
    (MkLocatedActionOccurrence before afterState earlier edge rest label split) =
  checkedHead edge rest (snd (alignedAppendSplit earlier (MoreTransitions edge rest)
    (replace {p = AlignedTransitions name key world error value nameEq keyEq} (sym split) aligned))) label
  where
    0 checkedHead : (step : Transition before afterState) -> {end : SystemState name key value world error} ->
      (tail : Transitions afterState end) ->
      AlignedTransitions name key world error value nameEq keyEq (MoreTransitions step tail) ->
      transitionAction step = action ->
      checkedApplyAction @{nameEq} @{keyEq} action before = Just (transitionTag step, afterState)
    checkedHead _ _ (AlignedStep label tag equation _ _) exact =
      replace {p = \selected => checkedApplyAction @{nameEq} @{keyEq} selected before = Just (tag, afterState)} exact equation

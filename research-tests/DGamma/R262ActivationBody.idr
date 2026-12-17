module DGamma.R262ActivationBody

import DGamma.Calculus
import Decidable.Equality

%default total
%unbound_implicits off

||| The body after an opening, made of checked Iter steps ending in one
||| checked Finish. These indices keep the actual intermediate states.
public export
data R262ActivationBody : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner : name) ->
  {first, last : SystemState name key value world error} -> Transitions first last -> Type where
  R262CheckedFinish : {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
    {first, last : SystemState name key value world error} ->
    (0 checked : checkedApplyAction @{nameEq} @{keyEq} (LAdvance owner) first = Just (LFinishTag, last)) ->
    R262ActivationBody nameEq keyEq owner {first} {last}
      (MoreTransitions (Fired {before = first} {afterState = last} nameEq keyEq (LAdvance owner) LFinishTag checked)
        (NoTransitions {state = last}))
  R262CheckedIter : {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
    {first, middle, last : SystemState name key value world error} ->
    (0 checked : checkedApplyAction @{nameEq} @{keyEq} (LAdvance owner) first = Just (LIterTag, middle)) ->
    (rest : Transitions middle last) -> (0 later : R262ActivationBody nameEq keyEq owner rest) ->
    R262ActivationBody nameEq keyEq owner {first} {last}
      (MoreTransitions (Fired {before = first} {afterState = middle} nameEq keyEq (LAdvance owner) LIterTag checked) rest)

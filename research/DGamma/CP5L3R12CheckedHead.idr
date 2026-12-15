module DGamma.CP5L3R12CheckedHead

import DGamma.Calculus
import DGamma.CP5L3R7CheckedWord
import Decidable.Equality

%default total
%unbound_implicits off

||| Decompose one nonempty word at its actual first transition. An explicit
||| action readback keeps raw head recognition separate from LTS inversion.
public export
data L3R12CheckedHead : (nameEq : DecEq Nat) -> (keyEq : DecEq Void) ->
  {first, end : SystemState Nat Void (const Unit) Unit Void} ->
  Action Nat Void (const Unit) Unit Void -> List (Action Nat Void (const Unit) Unit Void) ->
  Transitions first end -> Type where
  L3R12Uncons : {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
    {first, middle, end : SystemState Nat Void (const Unit) Unit Void} ->
    {action : Action Nat Void (const Unit) Unit Void} -> {word : List (Action Nat Void (const Unit) Unit Void)} ->
    (edge : Transition first middle) -> (tail : Transitions middle end) ->
    (0 exact : transitionAction edge = action) -> L3R7CheckedWord nameEq keyEq word tail ->
    L3R12CheckedHead nameEq keyEq action word (MoreTransitions edge tail)

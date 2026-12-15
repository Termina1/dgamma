module DGamma.CP5L3R12DiscardPlan

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R10WordSite
import Decidable.Equality

%default total
%unbound_implicits off

||| One raw-word segment of a discard-only registration scan. The remaining
||| word is not consumed. A close may be in that remainder: the physical
||| site is always relative to the entire suffix after the generated birth.
||| No transition or bilateral registration proof is an input to this plan.
public export
data L3R12DiscardPlan : (nameEq : DecEq Nat) ->
  Nat -> RegistrationIndexState Nat -> List (Action Nat Void (const Unit) Unit Void) ->
  Nat -> RegistrationIndexState Nat -> List (Action Nat Void (const Unit) Unit Void) -> Type where
  L3R12PlanEnd : {nameEq : DecEq Nat} -> {ordinal : Nat} ->
    {index : RegistrationIndexState Nat} -> {word : List (Action Nat Void (const Unit) Unit Void)} ->
    L3R12DiscardPlan nameEq ordinal index word ordinal index word
  L3R12PlanSkip : {nameEq : DecEq Nat} -> {ordinal, stopAt : Nat} ->
    {index, stopIndex : RegistrationIndexState Nat} ->
    {action : Action Nat Void (const Unit) Unit Void} ->
    {rest, remaining : List (Action Nat Void (const Unit) Unit Void)} ->
    (0 ordinary : isGeneratedRegistrationAction action = False) ->
    L3R12DiscardPlan nameEq (S ordinal) (advanceRegistrationIndex @{nameEq} ordinal action index)
      rest stopAt stopIndex remaining ->
    L3R12DiscardPlan nameEq ordinal index (action :: rest) stopAt stopIndex remaining
  L3R12PlanDrop : {nameEq : DecEq Nat} -> {ordinal, stopAt, child, parent, site : Nat} ->
    {index, stopIndex : RegistrationIndexState Nat} ->
    {component : Component Void (const Unit) Unit Void} ->
    {rest, remaining : List (Action Nat Void (const Unit) Unit Void)} ->
    (activation : RegistrationActivation Nat) ->
    (0 activated : eventParentActivation (registrationEventAt @{nameEq} ordinal index child parent component) = Just activation) ->
    (0 closes : L3R10WordSite site rest (LUnload parent)) ->
    L3R12DiscardPlan nameEq (S ordinal)
      (advanceDeletedRegistrationIndex @{nameEq} ordinal child parent component index)
      rest stopAt stopIndex remaining ->
    L3R12DiscardPlan nameEq ordinal index (OInsert child (ChildOf parent) component :: rest)
      stopAt stopIndex remaining

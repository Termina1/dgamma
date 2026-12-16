module DGamma.CP5L3R12NativeDiscardSegment

import DGamma.Calculus
import DGamma.CP3
import Decidable.Equality

%default total
%unbound_implicits off

||| An independently checked unary segment of an actual tape. The endpoint
||| is its actual unconsumed suffix, not an arbitrary state with equal data.
||| No generation bijection or opposite trace is part of this witness.
public export
data L3R12NativeDiscardSegment : (nameEq : DecEq Nat) ->
  {first, cut, end : SystemState Nat Void (const Unit) Unit Void} ->
  Nat -> RegistrationIndexState Nat -> Transitions first end ->
  Nat -> RegistrationIndexState Nat -> Transitions cut end -> Type where
  L3R12NativeEnd : {nameEq : DecEq Nat} ->
    {cut, end : SystemState Nat Void (const Unit) Unit Void} ->
    {ordinal : Nat} -> {index : RegistrationIndexState Nat} -> {suffix : Transitions cut end} ->
    L3R12NativeDiscardSegment nameEq ordinal index suffix ordinal index suffix
  L3R12NativeSkip : {nameEq : DecEq Nat} ->
    {first, middle, cut, end : SystemState Nat Void (const Unit) Unit Void} ->
    {ordinal, cutAt : Nat} -> {index, cutIndex : RegistrationIndexState Nat} -> {suffix : Transitions cut end} ->
    (action : Action Nat Void (const Unit) Unit Void) ->
    (edge : Transition first middle) -> (rest : Transitions middle end) ->
    (0 exact : transitionAction edge = action) -> (0 ordinary : isGeneratedRegistrationAction action = False) ->
    L3R12NativeDiscardSegment nameEq (S ordinal) (advanceRegistrationIndex @{nameEq} ordinal action index)
      rest cutAt cutIndex suffix ->
    L3R12NativeDiscardSegment nameEq ordinal index (MoreTransitions edge rest) cutAt cutIndex suffix
  L3R12NativeDrop : {nameEq : DecEq Nat} ->
    {first, middle, cut, end : SystemState Nat Void (const Unit) Unit Void} ->
    {ordinal, cutAt, child, parent : Nat} -> {index, cutIndex : RegistrationIndexState Nat} ->
    {component : Component Void (const Unit) Unit Void} -> {suffix : Transitions cut end} ->
    (edge : Transition first middle) -> (rest : Transitions middle end) ->
    (0 exact : transitionAction edge = OInsert child (ChildOf parent) component) ->
    DeletedClosingRegistration (registrationEventAt @{nameEq} ordinal index child parent component) rest ->
    L3R12NativeDiscardSegment nameEq (S ordinal) (advanceDeletedRegistrationIndex @{nameEq} ordinal child parent component index)
      rest cutAt cutIndex suffix ->
    L3R12NativeDiscardSegment nameEq ordinal index (MoreTransitions edge rest) cutAt cutIndex suffix

module DGamma.CP5L3R12ExternalInputWord

import DGamma.Calculus
import DGamma.CP3
import Decidable.Equality

%default total
%unbound_implicits off

||| Exact ordered external-input projection of a native tape, preserving
||| each physical ordinal. Unlike the registration leg, this must test the
||| before-state root status of retirements and removals.
public export
data L3R12ExternalInputWord : (nameEq : DecEq Nat) ->
  {first, end : SystemState Nat Void (const Unit) Unit Void} -> Nat -> Transitions first end ->
  List (Nat, Action Nat Void (const Unit) Unit Void) -> Type where
  L3R12ExternalEnd : {nameEq : DecEq Nat} -> {state : SystemState Nat Void (const Unit) Unit Void} ->
    {ordinal : Nat} -> L3R12ExternalInputWord nameEq ordinal (the (Transitions state state) NoTransitions) []
  L3R12ExternalSkip : {nameEq : DecEq Nat} -> {first, middle, end : SystemState Nat Void (const Unit) Unit Void} ->
    {ordinal : Nat} -> {events : List (Nat, Action Nat Void (const Unit) Unit Void)} ->
    (edge : Transition first middle) -> (tail : Transitions middle end) ->
    (0 internal : RootOrchestrationStep nameEq edge -> Void) ->
    L3R12ExternalInputWord nameEq (S ordinal) tail events ->
    L3R12ExternalInputWord nameEq ordinal (MoreTransitions edge tail) events
  L3R12ExternalKeep : {nameEq : DecEq Nat} -> {first, middle, end : SystemState Nat Void (const Unit) Unit Void} ->
    {ordinal : Nat} -> {events : List (Nat, Action Nat Void (const Unit) Unit Void)} ->
    (action : Action Nat Void (const Unit) Unit Void) ->
    (edge : Transition first middle) -> (tail : Transitions middle end) ->
    (0 external : RootOrchestrationStep nameEq edge) -> (0 exact : transitionAction edge = action) ->
    L3R12ExternalInputWord nameEq (S ordinal) tail events ->
    L3R12ExternalInputWord nameEq ordinal (MoreTransitions edge tail) ((ordinal, action) :: events)

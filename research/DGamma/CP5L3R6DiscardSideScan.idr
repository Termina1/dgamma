module DGamma.CP5L3R6DiscardSideScan

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| A unary spine for locating actual closed-origin events. Retained edges
||| advance the same index, but their match/pending payload is not repurposed.
public export
data L3R6DiscardSideScan :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (ordinal : Nat) -> (index : RegistrationIndexState name) ->
  {start, end : SystemState name key value world error} ->
  Transitions start end -> RegistrationIndexState name -> Type where
  L3R6DiscardSideEnd :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {ordinal : Nat} -> {index : RegistrationIndexState name} ->
    {state : SystemState name key value world error} ->
    L3R6DiscardSideScan nameEq ordinal index (the (Transitions state state) NoTransitions) index
  L3R6DiscardSideSkip :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {ordinal : Nat} -> {index, finalIndex : RegistrationIndexState name} ->
    {start, middle, end : SystemState name key value world error} ->
    (action : Action name key value world error) ->
    (step : Transition start middle) -> (rest : Transitions middle end) ->
    (0 exact : transitionAction step = action) ->
    L3R6DiscardSideScan nameEq (S ordinal) (advanceRegistrationIndex @{nameEq} ordinal action index) rest finalIndex ->
    L3R6DiscardSideScan nameEq ordinal index (MoreTransitions step rest) finalIndex
  L3R6DiscardSideClosed :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {ordinal : Nat} -> {index, finalIndex : RegistrationIndexState name} ->
    {start, middle, end : SystemState name key value world error} ->
    {child, parent : name} -> {component : Component key value world error} ->
    (step : Transition start middle) -> (rest : Transitions middle end) ->
    (0 exact : transitionAction step = OInsert child (ChildOf parent) component) ->
    (0 discarded : DeletedClosingRegistration (registrationEventAt @{nameEq} ordinal index child parent component) rest) ->
    L3R6DiscardSideScan nameEq (S ordinal) (advanceDeletedRegistrationIndex @{nameEq} ordinal child parent component index)
      rest finalIndex ->
    L3R6DiscardSideScan nameEq ordinal index (MoreTransitions step rest) finalIndex
  L3R6DiscardSideRetained :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {ordinal : Nat} -> {index, finalIndex : RegistrationIndexState name} ->
    {start, middle, end : SystemState name key value world error} ->
    {child, parent : name} -> {component : Component key value world error} ->
    (step : Transition start middle) -> (rest : Transitions middle end) ->
    (0 exact : transitionAction step = OInsert child (ChildOf parent) component) ->
    (0 retained : SurvivingRegistration (registrationEventAt @{nameEq} ordinal index child parent component) rest) ->
    L3R6DiscardSideScan nameEq (S ordinal) (advanceSurvivingRegistrationIndex @{nameEq} ordinal child parent component index)
      rest finalIndex ->
    L3R6DiscardSideScan nameEq ordinal index (MoreTransitions step rest) finalIndex

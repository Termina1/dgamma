module DGamma.CP5L3R22IndexPrefix

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Decidable.Equality

%default total
%unbound_implicits off

||| A snoc path through the original checked tape and the scanner's exact
||| indexing states. There is no constructor for a supplied or synthetic cut.
public export
data L3R22IndexPrefix :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) ->
  {initial, finalState : SystemState name key value world error} ->
  (whole : Transitions initial finalState) ->
  {current : SystemState name key value world error} ->
  Transitions current finalState -> Nat -> RegistrationIndexState name -> Type where
  L3R22AtOrigin :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} ->
    {initial, finalState : SystemState name key value world error} ->
    (whole : Transitions initial finalState) ->
    L3R22IndexPrefix nameEq whole whole Z emptyRegistrationIndex
  L3R22PastOrdinary :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} ->
    {initial, first, middle, finalState : SystemState name key value world error} ->
    {whole : Transitions initial finalState} ->
    {site : Nat} -> {index : RegistrationIndexState name} ->
    (action : Action name key value world error) ->
    (edge : Transition first middle) -> (rest : Transitions middle finalState) ->
    (0 shape : transitionAction edge = action) ->
    (0 ordinary : isGeneratedRegistrationAction action = False) ->
    L3R22IndexPrefix nameEq whole (MoreTransitions edge rest) site index ->
    L3R22IndexPrefix nameEq whole rest (S site) (advanceRegistrationIndex @{nameEq} site action index)
  L3R22PastDeleted :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} ->
    {initial, first, middle, finalState : SystemState name key value world error} ->
    {whole : Transitions initial finalState} ->
    {site : Nat} -> {index : RegistrationIndexState name} ->
    {child, parent : name} -> {component : Component key value world error} ->
    (edge : Transition first middle) -> (rest : Transitions middle finalState) ->
    (0 shape : transitionAction edge = OInsert child (ChildOf parent) component) ->
    (0 deleted : DeletedClosingRegistration (registrationEventAt @{nameEq} site index child parent component) rest) ->
    L3R22IndexPrefix nameEq whole (MoreTransitions edge rest) site index ->
    L3R22IndexPrefix nameEq whole rest (S site) (advanceDeletedRegistrationIndex @{nameEq} site child parent component index)
  L3R22PastRetained :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} ->
    {initial, first, middle, finalState : SystemState name key value world error} ->
    {whole : Transitions initial finalState} ->
    {site : Nat} -> {index : RegistrationIndexState name} ->
    {child, parent : name} -> {component : Component key value world error} ->
    (edge : Transition first middle) -> (rest : Transitions middle finalState) ->
    (0 shape : transitionAction edge = OInsert child (ChildOf parent) component) ->
    (0 retained : SurvivingRegistration (registrationEventAt @{nameEq} site index child parent component) rest) ->
    L3R22IndexPrefix nameEq whole (MoreTransitions edge rest) site index ->
    L3R22IndexPrefix nameEq whole rest (S site) (advanceSurvivingRegistrationIndex @{nameEq} site child parent component index)

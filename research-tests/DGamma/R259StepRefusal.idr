module DGamma.R259StepRefusal

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R239PhysicalTail
import DGamma.R258RootCursor
import DGamma.R259PairRefusal
import Decidable.Equality

%default total
%unbound_implicits off

public export
data R259StepRefusal : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root : name} -> {component : Component key value world error} -> {origin, position : Nat} ->
  R258RootCursor name key world error value protocol nameEq keyEq source root component origin position -> Type where
  R259AtEnd : {name, key, world, error : Type} -> {value : key -> Type} ->
    {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
    {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
    {root : name} -> {component : Component key value world error} -> {origin, position : Nat} ->
    {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
    (0 empty : transitionCount (afterActionOccurrence (actualOccurrence (rootSite packet))) = 0) -> R259StepRefusal packet
  R259AtNeighbor : {name, key, world, error : Type} -> {value : key -> Type} ->
    {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
    {initial, final, last : SystemState name key value world error} -> {source : Transitions initial final} ->
    {root : name} -> {component : Component key value world error} -> {origin, position : Nat} ->
    {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
    (right : Transition (actionAfterState (actualOccurrence (rootSite packet))) last) ->
    (rest : Transitions last (cursorFinal (rootCursor packet))) ->
    (0 headExact : MoreTransitions right rest = afterActionOccurrence (actualOccurrence (rootSite packet))) ->
    R259PairRefusal nameEq keyEq (actionBeforeState (actualOccurrence (rootSite packet))) root right ->
    R259StepRefusal packet

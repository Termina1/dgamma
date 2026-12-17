module DGamma.R265EarlyAtReachedHead

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R239PhysicalTail
import DGamma.R240SealedHead
import DGamma.R258RootCursor
import DGamma.R259EarlyView
import DGamma.R259ObserveEarly
import Decidable.Equality

%default total
%unbound_implicits off

||| Run the checked evaluator on the actual right request before the
||| actual pending root. Keep a missing or changed rule as observed.
public export
0 r265EarlyAtReachedHead : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root : name} -> {component : Component key value world error} -> {origin, position : Nat} ->
  (packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position) ->
  {request : Action name key value world error} ->
  (view : R240SuffixHead (afterActionOccurrence (actualOccurrence (rootSite packet))) request) ->
  R259EarlyView nameEq keyEq (actionBeforeState (actualOccurrence (rootSite packet)))
    (transitionAction (suffixHead view)) (transitionTag (suffixHead view))
r265EarlyAtReachedHead {nameEq} {keyEq} packet view =
  r259ObserveEarly nameEq keyEq (actionBeforeState (actualOccurrence (rootSite packet)))
    (transitionAction (suffixHead view)) (transitionTag (suffixHead view))

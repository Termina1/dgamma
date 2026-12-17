module DGamma.R262ExteriorViolation

import DGamma.Calculus
import DGamma.CP3

%default total
%unbound_implicits off

||| First selected lifecycle edge in one actual exterior segment. The
||| prefix cannot hide another such edge, and the native remaining suffix
||| is kept by the witness at the hit.
public export
data R262ExteriorViolation : {name, key, world, error : Type} -> {value : key -> Type} -> (owner : name) ->
  {first, last : SystemState name key value world error} -> Transitions first last -> Type where
  R262ExteriorHere : {name, key, world, error : Type} -> {value : key -> Type} -> {owner : name} ->
    {first, middle, last : SystemState name key value world error} ->
    (edge : Transition first middle) -> (rest : Transitions middle last) ->
    (0 life : isLifecycleAction (transitionAction edge) = True) -> (0 owned : transitionActor edge = owner) ->
    R262ExteriorViolation owner (MoreTransitions edge rest)
  R262ExteriorLater : {name, key, world, error : Type} -> {value : key -> Type} -> {owner : name} ->
    {first, middle, last : SystemState name key value world error} ->
    (edge : Transition first middle) -> (rest : Transitions middle last) ->
    (0 skip : isLifecycleAction (transitionAction edge) = True -> Not (transitionActor edge = owner)) ->
    (0 later : R262ExteriorViolation owner rest) -> R262ExteriorViolation owner (MoreTransitions edge rest)

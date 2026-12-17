module DGamma.R260AlignedBegin

import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP5O20BeginObservationSpike
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the right Begin from the exact aligned pair, keeping its actual end.
public export
0 r260AlignedBegin : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, middle, last : SystemState name key value world error} ->
  (left : Transition first middle) -> (right : Transition middle last) ->
  AlignedTransitions name key world error value nameEq keyEq (MoreTransitions left (MoreTransitions right NoTransitions)) ->
  transitionAction right = LBegin actor -> transitionTag right = LBeginTag ->
  O20BeginObservation name key world error value nameEq keyEq actor middle last
r260AlignedBegin nameEq keyEq actor {middle} {last} _ _
  (AlignedStep _ _ _ _ (AlignedStep action tag checked _ AlignedEnd)) label rule =
    case label of
      Refl => case rule of
        Refl => o20ObserveActualBegin nameEq keyEq actor middle last (MkBeginStep checked)

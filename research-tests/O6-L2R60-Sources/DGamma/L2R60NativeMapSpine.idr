module DGamma.L2R60NativeMapSpine

import Data.List
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R60OwnerEffectShape

%default total
%unbound_implicits off

||| A physical spine, with an effect-shape certificate for each actual
||| edge. An owner is computed from its edge, never supplied independently.
public export
data NativeMapSpine : {first, last : SystemState Nat Bool (\_ => Unit) Unit String} ->
  Transitions first last -> Type where
  NativeMapEnd : {state : SystemState Nat Bool (\_ => Unit) Unit String} ->
    NativeMapSpine (NoTransitions {state})
  NativeMapNext : {first, via, last : SystemState Nat Bool (\_ => Unit) Unit String} ->
    {edge : Transition first via} -> {tail : Transitions via last} ->
    OwnerEffectShape (transitionActor edge) (partialEffectMap edge) -> NativeMapSpine tail ->
    NativeMapSpine (MoreTransitions edge tail)

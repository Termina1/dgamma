module DGamma.R276TransposedExteriorCut

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19ActualCartesianSpike
import DGamma.CP5O19SurfaceSpike

%default total
%unbound_implicits off

||| Source adjacency pins the numeric boundary shared by its original and
||| transported selected widths. This says nothing about the reached cut.
public export
0 r276TransposedExteriorCut : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftActor, rightActor : name} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  (left : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftActor source) ->
  (right : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightActor source) ->
  (ordered : BlockBefore name key world error value nameEq keyEq source leftActor rightActor left right) ->
  transitionCount (betweenBlocks ordered) = Z ->
  transitionCount (traceBeforeBlock right) + actorBlockTransitionCount right =
    (transitionCount (traceBeforeBlock left) + actorBlockTransitionCount right) + actorBlockTransitionCount left
r276TransposedExteriorCut left right ordered adjacent =
  trans (cong (+ actorBlockTransitionCount right) (o19AdjacentBlockStartCount left right ordered adjacent))
    (trans (sym (plusAssociative (transitionCount (traceBeforeBlock left)) (actorBlockTransitionCount left) (actorBlockTransitionCount right)))
      (trans (cong (transitionCount (traceBeforeBlock left) +) (plusCommutative (actorBlockTransitionCount left) (actorBlockTransitionCount right)))
        (plusAssociative (transitionCount (traceBeforeBlock left)) (actorBlockTransitionCount right) (actorBlockTransitionCount left))))

module DGamma.R278MeasuredSelectionPair

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19UntouchedCoreSpike

%default total
%unbound_implicits off

||| The two moved placements, indexed by the exact target tape and the
||| original complete block widths. The target order is right then left.
public export
0 R278MeasuredSelectionPair :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {left, right : name} ->
  {first, sourceLast, targetLast : SystemState name key value world error} ->
  {source : Transitions first sourceLast} ->
  (oldLeft : LocatedOpenEpisodeBlock name key world error value nameEq keyEq left source) ->
  (oldRight : LocatedOpenEpisodeBlock name key world error value nameEq keyEq right source) ->
  Transitions first targetLast -> Type
R278MeasuredSelectionPair {name} {key} {world} {error} {value} {nameEq} {keyEq} {left} {right} oldLeft oldRight target =
  (O19MeasuredBlock name key world error value nameEq keyEq right target
    (transitionCount (traceBeforeBlock oldLeft)) (actorBlockTransitionCount oldRight),
   O19MeasuredBlock name key world error value nameEq keyEq left target
    (transitionCount (traceBeforeBlock oldLeft) + actorBlockTransitionCount oldRight) (actorBlockTransitionCount oldLeft))

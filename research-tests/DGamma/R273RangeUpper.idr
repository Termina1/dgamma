module DGamma.R273RangeUpper

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19SurfaceSpike

%default total
%unbound_implicits off

||| Use a bounded operational local coordinate to obtain the strict
||| upper bound at the dependent body end (not at the last edge).
public export
0 r273RangeUpper : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner tape) ->
  (position, at : Nat) -> LT position (actorBlockTransitionCount block) ->
  transitionCount (traceBeforeBlock block) + position = at ->
  LT at (transitionCount (prefixToBlockOpening block) + transitionCount (blockBody block))
r273RangeUpper block position at bound exact =
  replace {p = LT at}
    (trans (sym (plusSuccRightSucc (transitionCount (traceBeforeBlock block)) (transitionCount (blockBody block))))
      (cong (+ transitionCount (blockBody block))
        (sym (transitionPrefixLength (traceBeforeBlock block) (beginTransition (blockOpening block))))))
    (replace {p = \index => LT index (transitionCount (traceBeforeBlock block) + actorBlockTransitionCount block)} exact
      (replace {p = \index => LTE index (transitionCount (traceBeforeBlock block) + actorBlockTransitionCount block)}
        (sym (plusSuccRightSucc (transitionCount (traceBeforeBlock block)) position))
        (plusLteMonotoneLeft (transitionCount (traceBeforeBlock block)) (S position) (actorBlockTransitionCount block) bound)))

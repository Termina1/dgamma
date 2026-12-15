module DGamma.R275BlockTapeCount

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19CartesianLengthSpike
import DGamma.CP5O19ReachedBlocksSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R272BlockBodySplit

%default total
%unbound_implicits off

||| Account for a native tape by the authoritative block's start, its
||| width, and its own suffix. The suffix is not supplied independently.
public export
0 r275BlockTapeCount : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner tape) ->
  transitionCount tape = (transitionCount (traceBeforeBlock block) + actorBlockTransitionCount block) +
    transitionCount (traceAfterBlock block)
r275BlockTapeCount block =
  trans (cong transitionCount (sym (trans (appendTransitionsAssociative (prefixToBlockOpening block)
    (blockBody block) (traceAfterBlock block)) (r272BlockBodySplit block))))
    (trans (o19TransitionCountAppend (prefixThroughBlock block) (traceAfterBlock block))
      (cong (+ transitionCount (traceAfterBlock block)) (o19PrefixThroughCount block)))

module DGamma.R254ReadWithinBlock

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5RawClosingRankSpike
import DGamma.Metatheory
import DGamma.R254ReadWithinAppend
import DGamma.R254ReadAfterPrefix
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Pull an in-range global read back to the block's own Begin-plus-body.
||| The offset is measured in the physical source trace, not a label list.
public export
0 r254ReadWithinBlock :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, last : SystemState name key value world error} -> {source : Transitions first last} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq actor source) ->
  (position : Nat) -> LT position (actorBlockTransitionCount block) ->
  rawClosingActionAt name key world error value (transitionCount (traceBeforeBlock block) + position) source =
  rawClosingActionAt name key world error value position (actorBlockTrace block)
r254ReadWithinBlock {name} {key} {world} {error} {value} block position bound =
  trans (cong (rawClosingActionAt name key world error value (transitionCount (traceBeforeBlock block) + position))
    (sym (blockDecomposition block)))
    (trans (r254ReadAfterPrefix (traceBeforeBlock block) (appendTransitions (actorBlockTrace block) (traceAfterBlock block)) position)
      (r254ReadWithinAppend (actorBlockTrace block) (traceAfterBlock block) position bound))

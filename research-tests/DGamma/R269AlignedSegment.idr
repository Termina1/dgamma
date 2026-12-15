module DGamma.R269AlignedSegment

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Take alignment from the actual reached tape, eliminating just its
||| given prefix and outside suffix. No target grammar premise enters.
public export
0 r269AlignedSegment : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, start, end, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  (front : Transitions initial start) -> (segment : Transitions start end) -> (outside : Transitions end final) ->
  appendTransitions front (appendTransitions segment outside) = tape ->
  AlignedTransitions name key world error value nameEq keyEq tape ->
  AlignedTransitions name key world error value nameEq keyEq segment
r269AlignedSegment {name} {key} {world} {error} {value} {nameEq} {keyEq} front segment outside split aligned =
  fst (alignedAppendSplit segment outside (snd (alignedAppendSplit front (appendTransitions segment outside)
    (replace {p = AlignedTransitions name key world error value nameEq keyEq} (sym split) aligned))))

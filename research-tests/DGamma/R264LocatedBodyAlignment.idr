module DGamma.R264LocatedBodyAlignment

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Extract alignment from the actual source tape at the supplied located
||| block. The prefix, Begin and exterior are not part of this body.
public export
0 r264LocatedBodyAlignment : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner tape) ->
  AlignedTransitions name key world error value nameEq keyEq tape ->
  AlignedTransitions name key world error value nameEq keyEq (blockBody block)
r264LocatedBodyAlignment {name} {key} {world} {error} {value} {nameEq} {keyEq} block aligned =
  case snd (alignedAppendSplit (traceBeforeBlock block)
      (MoreTransitions (beginTransition (blockOpening block)) (appendTransitions (blockBody block) (traceAfterBlock block)))
      (replace {p = AlignedTransitions name key world error value nameEq keyEq} (sym (blockDecomposition block)) aligned)) of
    AlignedStep _ _ _ _ bodyAndLater =>
      fst (alignedAppendSplit (blockBody block) (traceAfterBlock block) bodyAndLater)

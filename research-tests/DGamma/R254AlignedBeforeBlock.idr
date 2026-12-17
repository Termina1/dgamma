module DGamma.R254AlignedBeforeBlock

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Use the real opening cut to split the original checked alignment.
public export
0 r254AlignedBeforeBlock :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, last : SystemState name key value world error} -> {tape : Transitions first last} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq actor tape) ->
  AlignedTransitions name key world error value nameEq keyEq tape ->
  AlignedTransitions name key world error value nameEq keyEq (traceBeforeBlock block)
r254AlignedBeforeBlock {name} {key} {world} {error} {value} {nameEq} {keyEq} block aligned =
  fst (alignedAppendSplit (traceBeforeBlock block)
    (MoreTransitions (beginTransition (blockOpening block)) (appendTransitions (blockBody block) (traceAfterBlock block)))
    (replace {p = AlignedTransitions name key world error value nameEq keyEq} (sym (blockDecomposition block)) aligned))

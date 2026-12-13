module DGamma.L2R57SplitAfter

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R33LeafBlocks
import DGamma.L2R47Order

%default total
%unbound_implicits off

||| Read the checked post-segment directly from the attached decomposition.
||| The post-segment is not assumed to be empty or reconstructed by replay.
export
0 splitAtAttachedThrough : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} ->
  {0 first, end : SystemState name key value world error} ->
  {0 whole : Transitions first end} ->
  (old : LocatedOpenEpisodeBlock name key world error value ne ke actor whole) ->
  whole = appendTransitions (appendTransitions (traceBeforeBlock old)
    (MoreTransitions (beginTransition (blockOpening old)) (blockBody old))) (traceAfterBlock old)
splitAtAttachedThrough old = trans (sym (blockDecomposition old))
  (sym (appendTransitionsAssociative (traceBeforeBlock old)
    (MoreTransitions (beginTransition (blockOpening old)) (blockBody old))
    (traceAfterBlock old)))

module DGamma.R272BlockBodySplit

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Expose the true block body cut after its own opening, preserving the
||| exact whole tape and the exterior suffix.
public export
0 r272BlockBodySplit : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner tape) ->
  appendTransitions (prefixToBlockOpening block) (appendTransitions (blockBody block) (traceAfterBlock block)) = tape
r272BlockBodySplit block = trans (appendTransitionsAssociative (traceBeforeBlock block)
  (MoreTransitions (beginTransition (blockOpening block)) NoTransitions)
  (appendTransitions (blockBody block) (traceAfterBlock block))) (blockDecomposition block)

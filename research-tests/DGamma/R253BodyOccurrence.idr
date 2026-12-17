module DGamma.R253BodyOccurrence

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R253SegmentOccurrence
import Decidable.Equality

%default total
%unbound_implicits off

||| Lift a body location to its own selected global tape, using the
||| actual opening and the block's decomposition equation.
public export
0 r253BodyOccurrence :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq actor tape) ->
  {action : Action name key value world error} ->
  LocatedActionOccurrence action (blockBody block) -> LocatedActionOccurrence action tape
r253BodyOccurrence block hit = r253SegmentOccurrence (prefixToBlockOpening block) (blockBody block) (traceAfterBlock block)
  (trans (appendTransitionsAssociative (traceBeforeBlock block)
    (MoreTransitions (beginTransition (blockOpening block)) NoTransitions)
    (appendTransitions (blockBody block) (traceAfterBlock block))) (blockDecomposition block)) hit

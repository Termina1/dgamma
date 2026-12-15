module DGamma.R272OwnerLifeBlockBounds

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5O19CartesianLengthSpike
import DGamma.CP5O19SanctionedOpeningGuardSpike
import DGamma.R269RetapeOrdinal
import DGamma.R272BlockBodySplit
import DGamma.R272ClearExcludesLife

%default total
%unbound_implicits off

||| All selected lifecycle occurrences lie at or after the block Begin
||| and strictly before its body end. These are physical ordinal bounds.
public export
0 r272OwnerLifeBlockBounds : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner tape) ->
  {request : Action name key value world error} -> (hit : LocatedActionOccurrence request tape) ->
  isLifecycleAction request = True -> actionOwner request = owner ->
  (LTE (transitionCount (traceBeforeBlock block)) (locatedActionOrdinal hit),
   LT (locatedActionOrdinal hit) (transitionCount (prefixToBlockOpening block) + transitionCount (blockBody block)))
r272OwnerLifeBlockBounds {tape} block {request} hit active owner =
  (start (replace {p = LocatedActionOccurrence request} (sym (blockDecomposition block)) hit)
    (r269RetapeOrdinal (sym (blockDecomposition block)) hit),
   stop (replace {p = LocatedActionOccurrence request} (sym throughExact) hit) (r269RetapeOrdinal (sym throughExact) hit))
  where
    0 throughExact : appendTransitions (prefixThroughBlock block) (traceAfterBlock block) = tape
    throughExact = trans (appendTransitionsAssociative (prefixToBlockOpening block) (blockBody block) (traceAfterBlock block))
      (r272BlockBodySplit block)

    0 start : (same : LocatedActionOccurrence request (appendTransitions (traceBeforeBlock block)
      (MoreTransitions (beginTransition (blockOpening block)) (appendTransitions (blockBody block) (traceAfterBlock block))))) ->
      locatedActionOrdinal same = locatedActionOrdinal hit -> LTE (transitionCount (traceBeforeBlock block)) (locatedActionOrdinal hit)
    start same observed = case deletionLocatedAppendClassification (traceBeforeBlock block)
        (MoreTransitions (beginTransition (blockOpening block)) (appendTransitions (blockBody block) (traceAfterBlock block))) same of
      DeletionLocatedInLeft prior _ => void (r272ClearExcludesLife (noEarlierLifecycle block) prior active owner)
      DeletionLocatedInRight _ at => replace {p = LTE (transitionCount (traceBeforeBlock block))}
        (trans (sym at) observed) (lteAddRight (transitionCount (traceBeforeBlock block)))

    0 stop : (same : LocatedActionOccurrence request (appendTransitions (prefixThroughBlock block) (traceAfterBlock block))) ->
      locatedActionOrdinal same = locatedActionOrdinal hit ->
      LT (locatedActionOrdinal hit) (transitionCount (prefixToBlockOpening block) + transitionCount (blockBody block))
    stop same observed = case deletionLocatedAppendClassification (prefixThroughBlock block) (traceAfterBlock block) same of
      DeletionLocatedInLeft inside at => replace {p = LT (locatedActionOrdinal hit)}
        (o19TransitionCountAppend (prefixToBlockOpening block) (blockBody block))
        (replace {p = \index => LT index (transitionCount (prefixThroughBlock block))}
          (trans (sym at) observed) (o19LocatedOrdinalBound inside))
      DeletionLocatedInRight later _ => void (r272ClearExcludesLife (noLaterLifecycle block) later active owner)

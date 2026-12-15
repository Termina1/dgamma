module DGamma.R276ActualSuffixLocation

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19CartesianLengthSpike
import DGamma.CP5O19ReachedBlocksSpike
import DGamma.CP5O19SanctionedOpeningGuardSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R269LocalHit
import DGamma.R269ReadLocalHit
import DGamma.R272BlockBodySplit

%default total
%unbound_implicits off

||| Localize the exact occurrence to the block's own source suffix, with
||| its physical prefix offset and actual prestate, not a repeated label.
public export
0 r276ActualSuffixLocation : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner source) ->
  {request : Action name key value world error} -> (hit : LocatedActionOccurrence request source) ->
  LTE (transitionCount (traceBeforeBlock block) + actorBlockTransitionCount block) (locatedActionOrdinal hit) ->
  R269LocalHit (prefixThroughBlock block) (traceAfterBlock block) hit
r276ActualSuffixLocation {source} block hit beyond =
  r269ReadLocalHit (prefixThroughBlock block) (traceAfterBlock block) NoTransitions
    (trans (cong (appendTransitions (prefixThroughBlock block)) (endNeutral (traceAfterBlock block))) exact)
    hit (replace {p = \n => LTE n (locatedActionOrdinal hit)} (sym (o19PrefixThroughCount block)) beyond)
    (replace {p = LT (locatedActionOrdinal hit)}
      (trans (cong transitionCount (sym exact)) (o19TransitionCountAppend (prefixThroughBlock block) (traceAfterBlock block)))
      (o19LocatedOrdinalBound hit))
  where
    0 exact : appendTransitions (prefixThroughBlock block) (traceAfterBlock block) = source
    exact = trans (appendTransitionsAssociative (prefixToBlockOpening block) (blockBody block) (traceAfterBlock block))
      (r272BlockBodySplit block)

    0 endNeutral : {first, end : SystemState name key value world error} ->
      (segment : Transitions first end) -> appendTransitions segment NoTransitions = segment
    endNeutral NoTransitions = Refl
    endNeutral (MoreTransitions edge rest) = cong (MoreTransitions edge) (endNeutral rest)

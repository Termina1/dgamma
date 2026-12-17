module DGamma.R269LocateSegment

import Data.Nat
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5O19SanctionedOpeningGuardSpike
import DGamma.R269RetapeOrdinal

%default total
%unbound_implicits off

||| Restrict an already located occurrence to a literal middle segment.
||| Both outside branches are excluded by its exact physical coordinate.
public export
0 r269LocateSegment : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, start, end, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  (front : Transitions initial start) -> (segment : Transitions start end) -> (outside : Transitions end final) ->
  (0 split : appendTransitions front (appendTransitions segment outside) = tape) ->
  {request : Action name key value world error} -> (hit : LocatedActionOccurrence request tape) ->
  LTE (transitionCount front) (locatedActionOrdinal hit) ->
  LT (locatedActionOrdinal hit) (transitionCount front + transitionCount segment) ->
  (local : LocatedActionOccurrence request segment ** locatedActionOrdinal hit = transitionCount front + locatedActionOrdinal local)
r269LocateSegment front segment outside split {request} hit afterFront beforeEnd =
  read (replace {p = LocatedActionOccurrence request} (sym split) hit) (r269RetapeOrdinal (sym split) hit)
  where
    0 read : (sameHit : LocatedActionOccurrence request (appendTransitions front (appendTransitions segment outside))) ->
      locatedActionOrdinal sameHit = locatedActionOrdinal hit ->
      (local : LocatedActionOccurrence request segment ** locatedActionOrdinal hit = transitionCount front + locatedActionOrdinal local)
    read sameHit sameAt = case deletionLocatedAppendClassification front (appendTransitions segment outside) sameHit of
      DeletionLocatedInLeft prior at => void (LTImpliesNotGTE (o19LocatedOrdinalBound prior)
        (replace {p = LTE (transitionCount front)} (trans (sym sameAt) at) afterFront))
      DeletionLocatedInRight suffixHit at => case deletionLocatedAppendClassification segment outside suffixHit of
        DeletionLocatedInLeft local localAt => (local ** trans (trans (sym sameAt) at) (cong (transitionCount front +) localAt))
        DeletionLocatedInRight gone goneAt => void (LTImpliesNotGTE beforeEnd
          (replace {p = LTE (transitionCount front + transitionCount segment)}
            (trans (sym (trans at (cong (transitionCount front +) goneAt))) sameAt)
            (plusLteMonotoneLeft (transitionCount front) (transitionCount segment)
              (transitionCount segment + locatedActionOrdinal gone) (lteAddRight (transitionCount segment)))))

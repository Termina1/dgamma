module DGamma.R273ExteriorPendingRejectsImage

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19SurfaceSpike
import DGamma.R273BodyOccurrenceRange
import DGamma.R273ImageNeedsPendingInBody

%default total
%unbound_implicits off

||| If any actual owner candidate leaves pending exterior, no separately
||| imposed range requirement for a post-pending original image can hold.
public export
0 r273ExteriorPendingRejectsImage : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner, root : name} -> {component : Component key value world error} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner tape) ->
  (opening : LocatedActionOccurrence (LBegin owner) tape) -> (pending : LocatedActionOccurrence (OInsert root Root component) tape) ->
  LT (locatedActionOrdinal opening) (locatedActionOrdinal pending) ->
  Either (LT (locatedActionOrdinal pending) (transitionCount (traceBeforeBlock block)))
         (LTE (transitionCount (traceBeforeBlock block) + actorBlockTransitionCount block) (locatedActionOrdinal pending)) ->
  (position, imageAt : Nat) -> LT (locatedActionOrdinal pending) imageAt ->
  LT position (actorBlockTransitionCount block) -> transitionCount (traceBeforeBlock block) + position = imageAt -> Void
r273ExteriorPendingRejectsImage block opening pending afterOpening exterior position imageAt afterPending inRange exact =
  case r273ImageNeedsPendingInBody block opening pending afterOpening position imageAt afterPending inRange exact of
    (local ** localAt) => case r273BodyOccurrenceRange block (locatedActionOrdinal pending) local localAt of
      (pendingPosition ** (pendingBound, pendingAt)) => case exterior of
        Left earlier => LTImpliesNotGTE earlier (replace {p = LTE (transitionCount (traceBeforeBlock block))}
          pendingAt (lteAddRight (transitionCount (traceBeforeBlock block))))
        Right later => LTImpliesNotGTE
          (replace {p = \at => LT at (transitionCount (traceBeforeBlock block) + actorBlockTransitionCount block)} pendingAt
            (replace {p = \at => LTE at (transitionCount (traceBeforeBlock block) + actorBlockTransitionCount block)}
              (sym (plusSuccRightSucc (transitionCount (traceBeforeBlock block)) pendingPosition))
              (plusLteMonotoneLeft (transitionCount (traceBeforeBlock block)) (S pendingPosition)
                (actorBlockTransitionCount block) pendingBound))) later

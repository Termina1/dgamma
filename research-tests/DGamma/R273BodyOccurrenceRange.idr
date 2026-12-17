module DGamma.R273BodyOccurrenceRange

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19SanctionedOpeningGuardSpike

%default total
%unbound_implicits off

||| A localized occurrence inherits the actual block coordinate after
||| its Begin. This is the coordinate read by operational disjointness.
public export
0 r273BodyOccurrenceRange : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner tape) ->
  {request : Action name key value world error} -> (at : Nat) ->
  (local : LocatedActionOccurrence request (blockBody block)) ->
  at = transitionCount (prefixToBlockOpening block) + locatedActionOrdinal local ->
  (position : Nat ** (LT position (actorBlockTransitionCount block),
    transitionCount (traceBeforeBlock block) + position = at))
r273BodyOccurrenceRange block at local exact =
  (S (locatedActionOrdinal local) ** (LTESucc (o19LocatedOrdinalBound local),
    trans (sym (plusSuccRightSucc (transitionCount (traceBeforeBlock block)) (locatedActionOrdinal local)))
      (trans (cong (+ locatedActionOrdinal local)
        (sym (transitionPrefixLength (traceBeforeBlock block) (beginTransition (blockOpening block))))) (sym exact))))

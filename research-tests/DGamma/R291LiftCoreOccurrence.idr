module DGamma.R291LiftCoreOccurrence

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19SurfaceSpike
import DGamma.R236ReselectionGeometry
import DGamma.R266EmbedOccurrence

%default total
%unbound_implicits off

||| Lift an actual core hit straight into the original tape. Its block
||| offset includes the opening Begin; its original pre-state is unchanged.
public export
0 r291LiftCoreOccurrence :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {first, final : SystemState name key value world error} -> {source : Transitions first final} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner source) ->
  {cut : SystemState name key value world error} ->
  (core : Transitions (blockStart block) cut) -> (bundle : Transitions cut (blockEnd block)) ->
  appendTransitions core bundle = blockBody block ->
  {action : Action name key value world error} -> (local : LocatedActionOccurrence action core) ->
  (hit : LocatedActionOccurrence action source **
    (actionBeforeState hit = actionBeforeState local,
     transitionTag (locatedTransition hit) = transitionTag (locatedTransition local),
     transitionCount (traceBeforeBlock block) + S (locatedActionOrdinal local) = locatedActionOrdinal hit))
r291LiftCoreOccurrence {source} block core bundle bodyExact local =
  case r266EmbedOccurrence source (prefixToBlockOpening block) core
      (appendTransitions bundle (traceAfterBlock block)) split local of
    (hit ** (stateExact, position, tagExact)) =>
      (hit ** (stateExact, tagExact,
        trans (sym (plusSuccRightSucc (transitionCount (traceBeforeBlock block)) (locatedActionOrdinal local)))
          (trans (cong (+ locatedActionOrdinal local)
            (sym (transitionPrefixLength (traceBeforeBlock block) (beginTransition (blockOpening block))))) (sym position))))
  where
    0 split : appendTransitions (prefixToBlockOpening block)
      (appendTransitions core (appendTransitions bundle (traceAfterBlock block))) = source
    split = trans (cong (appendTransitions (prefixToBlockOpening block))
      (trans (sym (appendTransitionsAssociative core bundle (traceAfterBlock block)))
        (cong (\segment => appendTransitions segment (traceAfterBlock block)) bodyExact)))
      (r236LocatedNativeSplit block)

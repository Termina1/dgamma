module DGamma.R291ReleaseBeforeBundleHit

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19SurfaceSpike
import DGamma.R236NativeTape
import DGamma.R236ReselectionGeometry
import DGamma.R266EmbedOccurrence

%default total
%unbound_implicits off

||| Lift any actual bundle position into the original tape. The release
||| read at the preceding core lies strictly before this physical hit.
public export
0 r291ReleaseBeforeBundleHit :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner source) ->
  {cut : SystemState name key value world error} ->
  (core : Transitions (blockStart block) cut) -> (bundle : Transitions cut (blockEnd block)) ->
  appendTransitions core bundle = blockBody block ->
  {child : name} -> (release : LocatedActionOccurrence (ORemove child) source) -> (releasedAt : Nat) ->
  transitionCount (traceBeforeBlock block) + releasedAt = locatedActionOrdinal release ->
  LT releasedAt (S (transitionCount core)) ->
  {action : Action name key value world error} -> (local : LocatedActionOccurrence action bundle) ->
  (hit : LocatedActionOccurrence action source **
    (transitionCount (traceBeforeBlock block) + S (transitionCount core + locatedActionOrdinal local) = locatedActionOrdinal hit,
     LT (locatedActionOrdinal release) (locatedActionOrdinal hit)))
r291ReleaseBeforeBundleHit {source} block core bundle exact release releasedAt releaseAt releasedEarly local =
  case r266EmbedOccurrence source (appendTransitions (prefixToBlockOpening block) core) bundle (traceAfterBlock block) split local of
    (hit ** (_, at, _)) =>
      (hit ** (trans (sym offset) (sym at),
        replace {p = LT (locatedActionOrdinal release)} (trans (sym offset) (sym at))
          (replace {p = \earlier => LT earlier (transitionCount (traceBeforeBlock block) + S (transitionCount core + locatedActionOrdinal local))}
            releaseAt (addStart releasedEarly))))
  where
    0 split : appendTransitions (appendTransitions (prefixToBlockOpening block) core)
        (appendTransitions bundle (traceAfterBlock block)) = source
    split = trans (appendTransitionsAssociative (prefixToBlockOpening block) core (appendTransitions bundle (traceAfterBlock block)))
      (trans (cong (appendTransitions (prefixToBlockOpening block))
        (trans (sym (appendTransitionsAssociative core bundle (traceAfterBlock block)))
          (cong (\segment => appendTransitions segment (traceAfterBlock block)) exact))) (r236LocatedNativeSplit block))

    0 offset : transitionCount (appendTransitions (prefixToBlockOpening block) core) + locatedActionOrdinal local =
      transitionCount (traceBeforeBlock block) + S (transitionCount core + locatedActionOrdinal local)
    offset = trans (cong (+ locatedActionOrdinal local) (r236NativeAppendCount (prefixToBlockOpening block) core))
      (trans (sym (plusAssociative (transitionCount (prefixToBlockOpening block)) (transitionCount core) (locatedActionOrdinal local)))
        (trans (cong (+ (transitionCount core + locatedActionOrdinal local))
          (transitionPrefixLength (traceBeforeBlock block) (beginTransition (blockOpening block))))
          (plusSuccRightSucc (transitionCount (traceBeforeBlock block)) (transitionCount core + locatedActionOrdinal local))))

    0 addStart : LT releasedAt (S (transitionCount core)) ->
      LT (transitionCount (traceBeforeBlock block) + releasedAt)
        (transitionCount (traceBeforeBlock block) + S (transitionCount core + locatedActionOrdinal local))
    addStart strict = replace {p = \n => LTE n
        (transitionCount (traceBeforeBlock block) + S (transitionCount core + locatedActionOrdinal local))}
      (sym (plusSuccRightSucc (transitionCount (traceBeforeBlock block)) releasedAt))
      (plusLteMonotoneLeft (transitionCount (traceBeforeBlock block)) (S releasedAt)
        (S (transitionCount core + locatedActionOrdinal local))
        (transitive strict (LTESucc (lteAddRight (transitionCount core)))))

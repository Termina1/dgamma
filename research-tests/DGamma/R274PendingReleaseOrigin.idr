module DGamma.R274PendingReleaseOrigin

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianLengthSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R239PhysicalTail
import DGamma.R266EmbedOccurrence
import DGamma.R269ReleaseSourceBound
import DGamma.R269Sweep
import DGamma.R269SweepCrossedOrigin
import DGamma.R273PendingInterval

%default total
%unbound_implicits off

||| Follow any proposed first-cell Release, not an R271-selected one.
||| Its physical Remove lies inside the measured pre-pending body and
||| therefore moved exactly once from the right in this admitted sweep.
public export
0 r274PendingReleaseOrigin : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  {owner, root : name} -> {component : Component key value world error} -> {lo, hi : Nat} ->
  {pending : R239MeasuredSite (OInsert root Root component) OInsertTag hi target} ->
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target} ->
  R269Sweep lo hi chain -> (observed : R273PendingInterval nameEq keyEq owner root component lo hi pending) ->
  (release : AttachedRelease name key world error value nameEq owner (body observed) component) ->
  (hit : LocatedActionOccurrence (ORemove (releasedChild release)) target **
    (actionBeforeState hit = actionBeforeState (releaseOccurrence release),
     LTE (S lo) (locatedActionOrdinal hit), LT (locatedActionOrdinal hit) hi,
     locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) hit) = S (locatedActionOrdinal hit)))
r274PendingReleaseOrigin {target} {lo} {hi} sweep observed release =
  read (appendTransitions (earlier observed) (MoreTransitions (beginTransition (opening observed)) NoTransitions))
    (trans (appendTransitionsAssociative (earlier observed) (MoreTransitions (beginTransition (opening observed)) NoTransitions)
      (appendTransitions (body observed) (exterior observed))) (intervalExact observed))
    (trans (transitionPrefixLength (earlier observed) (beginTransition (opening observed))) (cong S (earlierAt observed)))
  where
    0 read : (front : Transitions initial (opened observed)) ->
      appendTransitions front (appendTransitions (body observed) (exterior observed)) = target -> transitionCount front = S lo ->
      (hit : LocatedActionOccurrence (ORemove (releasedChild release)) target **
        (actionBeforeState hit = actionBeforeState (releaseOccurrence release),
         LTE (S lo) (locatedActionOrdinal hit), LT (locatedActionOrdinal hit) hi,
         locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) hit) = S (locatedActionOrdinal hit)))
    read front exact width = case r266EmbedOccurrence target front (body observed) (exterior observed) exact (releaseOccurrence release) of
      (hit ** (state, at, _)) => close hit state (trans at (cong (+ locatedActionOrdinal (releaseOccurrence release)) width))
        (replace {p = \end => LT (locatedActionOrdinal hit) end}
          (trans (o19TransitionCountAppend front (body observed)) (trans (cong (+ transitionCount (body observed)) width) (bodyEndAt observed)))
          (replace {p = \slot => LT slot (transitionCount (appendTransitions front (body observed)))} (sym at)
            (r269ReleaseSourceBound front (body observed) (releaseOccurrence release))))
      where
        0 close : (hit : LocatedActionOccurrence (ORemove (releasedChild release)) target) ->
          actionBeforeState hit = actionBeforeState (releaseOccurrence release) ->
          locatedActionOrdinal hit = S lo + locatedActionOrdinal (releaseOccurrence release) -> LT (locatedActionOrdinal hit) hi ->
          (hit : LocatedActionOccurrence (ORemove (releasedChild release)) target **
            (actionBeforeState hit = actionBeforeState (releaseOccurrence release),
             LTE (S lo) (locatedActionOrdinal hit), LT (locatedActionOrdinal hit) hi,
             locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) hit) = S (locatedActionOrdinal hit)))
        close hit state at upper = (hit ** (state, replace {p = LTE (S lo)} (sym at) (lteAddRight (S lo)), upper,
          r269SweepCrossedOrigin sweep hit (replace {p = \slot => LTE lo slot} (sym at) (lteSuccLeft (lteAddRight (S lo)))) upper))

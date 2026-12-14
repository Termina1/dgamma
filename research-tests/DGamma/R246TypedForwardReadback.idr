module DGamma.R246TypedForwardReadback

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19OrdinalPlanSpike
import DGamma.CP5O19PhysicalOriginSpike
import DGamma.CP5O19SanctionedOpeningGuardSpike
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow a selected source occurrence to a real typed target occurrence.
||| The same sealed map gives back its source coordinate and tag. Any
||| other reached occurrence with that origin has the very same coordinate.
public export
0 r246TypedForwardReadback :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) ->
  {action : Action name key value world error} -> (original : LocatedActionOccurrence action source) ->
  (reached : LocatedActionOccurrence action target **
    (locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) reached) = locatedActionOrdinal original,
     transitionTag (locatedTransition reached) = transitionTag (locatedTransition original),
     (other : LocatedActionOccurrence action target) ->
       locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) other) = locatedActionOrdinal original ->
       locatedActionOrdinal other = locatedActionOrdinal reached))
r246TypedForwardReadback {source} {target} chain {action} original =
  case o19ForwardFinitePhysical chain (locatedActionOrdinal original) (o19LocatedOrdinalBound original) of
    MkO19ForwardPhysicalHit _ (MkO19OccurrenceAt request hit _) origin =>
      observe request hit origin (o19SamePhysicalLabels
        (replace {p = \index => O19PhysicalAt (locatedTransition (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) hit)) index source}
          origin (o19LocatedPhysical (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) hit))) (o19LocatedPhysical original))
  where
    0 observe : (request : Action name key value world error) -> (hit : LocatedActionOccurrence request target) ->
      locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) hit) = locatedActionOrdinal original ->
      (transitionAction (locatedTransition (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) hit)) = transitionAction (locatedTransition original),
       transitionTag (locatedTransition (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) hit)) = transitionTag (locatedTransition original),
       transitionActor (locatedTransition (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) hit)) = transitionActor (locatedTransition original)) ->
      (reached : LocatedActionOccurrence action target **
        (locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) reached) = locatedActionOrdinal original,
         transitionTag (locatedTransition reached) = transitionTag (locatedTransition original),
         (other : LocatedActionOccurrence action target) ->
           locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) other) = locatedActionOrdinal original ->
           locatedActionOrdinal other = locatedActionOrdinal reached))
    observe request hit origin (same, tag, _) =
      relabel request (trans (sym (locatedAction (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) hit)))
        (trans same (locatedAction original))) hit origin
        (trans (sym (replayActionTagPreserved (finiteDerivationOccurrenceCorrespondence chain) hit)) tag)
      where
        0 relabel : (request : Action name key value world error) -> request = action ->
          (hit : LocatedActionOccurrence request target) ->
          locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) hit) = locatedActionOrdinal original ->
          transitionTag (locatedTransition hit) = transitionTag (locatedTransition original) ->
          (reached : LocatedActionOccurrence action target **
            (locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) reached) = locatedActionOrdinal original,
             transitionTag (locatedTransition reached) = transitionTag (locatedTransition original),
             (other : LocatedActionOccurrence action target) ->
               locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) other) = locatedActionOrdinal original ->
               locatedActionOrdinal other = locatedActionOrdinal reached))
        relabel _ Refl reached origin tag = (reached ** (origin, tag,
          \other, sameOrigin => o19FiniteOrdinalInjective chain other reached (trans sameOrigin (sym origin))))

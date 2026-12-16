module DGamma.R286OpeningRightGuard

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19AdjacentReplayProducerSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R259ActivationKind
import DGamma.R259ReadActivation
import DGamma.R281InspectReachedActivation
import DGamma.R285StoredOrdinal
import DGamma.R286OriginalOpeningCut
import DGamma.R286PaperRightGuard

%default total
%unbound_implicits off

||| The right hit at the selected opening's original coordinate is a
||| checked Begin of that block's owner. Its actual right activation guard
||| accepts. The label and tag are conclusions of the exact source cut,
||| not tests used to find the hit or permission to cross its left.
public export
0 r286OpeningRightGuard :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  (prior : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner source) ->
  {action : Action name key value world error} -> (hit : LocatedActionOccurrence action (cursorTrace prior)) ->
  r285StoredOrdinal prior hit = transitionCount (traceBeforeBlock block) ->
  (transitionAction (locatedTransition hit) = LBegin owner,
   transitionTag (locatedTransition hit) = LBeginTag,
   (accepted : (PaperActivationStep (locatedTransition hit), transitionActor (locatedTransition hit) = owner) **
     r281InspectReachedActivation nameEq owner (locatedTransition hit) = Right accepted))
r286OpeningRightGuard {name} {key} {world} {error} {value} {nameEq} {owner} {sourceLast} {source} prior block {action} hit at =
  use (justInjective (cong firstLabel (r286OriginalOpeningCut prior block hit at)))
  where
    0 origin : LocatedActionOccurrence action source
    origin = replayActionOrigin (finiteDerivationOccurrenceCorrespondence (cursorDerivation prior)) hit

    0 firstLabel : (at : SystemState name key value world error ** Transitions at sourceLast) ->
      Maybe (Action name key value world error, RuleTag)
    firstLabel (_ ** NoTransitions) = Nothing
    firstLabel (_ ** MoreTransitions edge _) = Just (transitionAction edge, transitionTag edge)

    0 use : (transitionAction (locatedTransition origin), transitionTag (locatedTransition origin)) = (LBegin owner, LBeginTag) ->
      (transitionAction (locatedTransition hit) = LBegin owner,
       transitionTag (locatedTransition hit) = LBeginTag,
       (accepted : (PaperActivationStep (locatedTransition hit), transitionActor (locatedTransition hit) = owner) **
         r281InspectReachedActivation nameEq owner (locatedTransition hit) = Right accepted))
    use label = checked (trans (locatedAction hit) (trans (sym (locatedAction origin)) (cong fst label)))
        (trans (sym (replayActionTagPreserved (finiteDerivationOccurrenceCorrespondence (cursorDerivation prior)) hit)) (cong snd label))
      where
        0 checked : (request : transitionAction (locatedTransition hit) = LBegin owner) ->
          (tag : transitionTag (locatedTransition hit) = LBeginTag) ->
          (transitionAction (locatedTransition hit) = LBegin owner,
           transitionTag (locatedTransition hit) = LBeginTag,
           (accepted : (PaperActivationStep (locatedTransition hit), transitionActor (locatedTransition hit) = owner) **
             r281InspectReachedActivation nameEq owner (locatedTransition hit) = Right accepted))
        checked request tag = (request, tag,
          snd (r286PaperRightGuard nameEq owner (locatedTransition hit) (PaperBeginStep request tag)
            (trans (o19TransitionActorOwner (locatedTransition hit)) (cong actionOwner request))))

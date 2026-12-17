module DGamma.R288RightGuardFromRoster

import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R259ActivationKind
import DGamma.R259ReadActivation
import DGamma.R281InspectReachedActivation
import DGamma.R285StoredOrdinal
import DGamma.R288OriginalRightGuard
import DGamma.R288OrchestrationBodyMember

%default total
%unbound_implicits off

||| A roster of owned paper activations on the ORIGINAL strict body rules
||| out the orchestration arm of the right guard at this supplied exact hit.
||| It provides neither a hit nor a statement about the outer dispatcher.
public export
0 r288RightGuardFromRoster :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  (prior : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source) ->
  (0 roster : {a, b : SystemState name key value world error} -> (edge : Transition a b) ->
    OccursIn edge (blockBody block) -> (PaperActivationStep edge, transitionActor edge = rightOwner)) ->
  {request : Action name key value world error} -> (hit : LocatedActionOccurrence request (cursorTrace prior)) ->
  (offset : Nat) -> LT offset (actorBlockTransitionCount block) ->
  transitionCount (traceBeforeBlock block) + offset = r285StoredOrdinal prior hit ->
  (accepted : (PaperActivationStep (locatedTransition hit), transitionActor (locatedTransition hit) = rightOwner) **
    r281InspectReachedActivation nameEq rightOwner (locatedTransition hit) = Right accepted)
r288RightGuardFromRoster {leftOwner} {source} {request} bundle prior block roster hit offset bound at =
  case r288OriginalRightGuard {leftOwner} bundle prior block hit offset bound at of
    Right accepted => accepted
    Left (_, role, notPaper) => void (notPaper (carry (Builtin.fst
      (roster (locatedTransition origin) (r288OrchestrationBodyMember role)))))
  where
    0 origin : LocatedActionOccurrence request source
    origin = replayActionOrigin (finiteDerivationOccurrenceCorrespondence (cursorDerivation prior)) hit

    0 sameAction : transitionAction (locatedTransition hit) = transitionAction (locatedTransition origin)
    sameAction = trans (locatedAction hit) (sym (locatedAction origin))

    0 sameTag : transitionTag (locatedTransition origin) = transitionTag (locatedTransition hit)
    sameTag = replayActionTagPreserved (finiteDerivationOccurrenceCorrespondence (cursorDerivation prior)) hit

    0 carry : PaperActivationStep (locatedTransition origin) -> PaperActivationStep (locatedTransition hit)
    carry (PaperBeginStep action tag) = PaperBeginStep (trans sameAction action) (trans (sym sameTag) tag)
    carry (PaperIterStep action tag) = PaperIterStep (trans sameAction action) (trans (sym sameTag) tag)
    carry (PaperFinishStep action tag) = PaperFinishStep (trans sameAction action) (trans (sym sameTag) tag)

module DGamma.R286ReadExactRightCase

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19AdjacentReplayProducerSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R264ControlRow
import DGamma.R264RegistrationRow
import DGamma.R279BodyOrchestrationAt
import DGamma.R279BundleOrchestrationCell
import DGamma.R279CoreOrchestrationCell
import DGamma.R280OriginalRightCell
import DGamma.R285StoredOrdinal
import DGamma.R286OriginalRightMember

%default total
%unbound_implicits off

||| Read the right role at the exact original block offset. Orchestration
||| remains an original located role; in the activation case, the sealed
||| correspondence gives that same paper rule on this actual reached hit.
public export
0 r286ReadExactRightCase :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  (prior : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
  (rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source) ->
  {action : Action name key value world error} -> (hit : LocatedActionOccurrence action (cursorTrace prior)) ->
  (offset : Nat) -> LT offset (actorBlockTransitionCount rightBlock) ->
  transitionCount (traceBeforeBlock rightBlock) + offset = r285StoredOrdinal prior hit ->
  Either (R279BodyOrchestrationAt rightBlock
      (locatedTransition (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (cursorDerivation prior)) hit)),
    Not (PaperActivationStep (locatedTransition hit)))
    (PaperActivationStep (locatedTransition (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (cursorDerivation prior)) hit)),
     PaperActivationStep (locatedTransition hit), transitionActor (locatedTransition hit) = rightOwner)
r286ReadExactRightCase {name} {key} {world} {error} {value} {nameEq} {keyEq} {leftOwner} {rightOwner} {source}
    bundle prior rightBlock {action} hit offset inside originAt =
  case r280OriginalRightCell nameEq keyEq rightOwner leftOwner source rightBlock (replayAligned bundle) (locatedTransition origin)
    (r286OriginalRightMember prior rightBlock hit offset inside originAt) of
      Left role => Left (role, notPaper (trans (cong isLifecycleAction sameAction) (originalNonlife role)))
      Right (paper, owns) => Right (paper, reachedPaper paper,
        trans (o19TransitionActorOwner (locatedTransition hit)) (trans (cong actionOwner sameAction)
          (trans (sym (o19TransitionActorOwner (locatedTransition origin))) owns)))
  where
    0 origin : LocatedActionOccurrence action source
    origin = replayActionOrigin (finiteDerivationOccurrenceCorrespondence (cursorDerivation prior)) hit

    0 sameAction : transitionAction (locatedTransition hit) = transitionAction (locatedTransition origin)
    sameAction = trans (locatedAction hit) (sym (locatedAction origin))

    0 sameTag : transitionTag (locatedTransition origin) = transitionTag (locatedTransition hit)
    sameTag = replayActionTagPreserved (finiteDerivationOccurrenceCorrespondence (cursorDerivation prior)) hit

    0 reachedPaper : PaperActivationStep (locatedTransition origin) -> PaperActivationStep (locatedTransition hit)
    reachedPaper (PaperBeginStep request tag) = PaperBeginStep (trans sameAction request) (trans (sym sameTag) tag)
    reachedPaper (PaperIterStep request tag) = PaperIterStep (trans sameAction request) (trans (sym sameTag) tag)
    reachedPaper (PaperFinishStep request tag) = PaperFinishStep (trans sameAction request) (trans (sym sameTag) tag)

    0 controlNonlife : {controlled : name} -> {request : Action name key value world error} ->
      O19LocalControl controlled request -> isLifecycleAction request = False
    controlNonlife LocalRetire = Refl
    controlNonlife LocalRemove = Refl

    0 originalNonlife : R279BodyOrchestrationAt rightBlock (locatedTransition origin) ->
      isLifecycleAction (transitionAction (locatedTransition origin)) = False
    originalNonlife role = case orchestrationOrigin role of
      Left (_, R279CoreChildBirth _ _ row) => cong isLifecycleAction (registrationRequest row)
      Left (_, R279CoreChildControl _ control row) =>
        trans (cong isLifecycleAction (controlRequest row)) (controlNonlife control)
      Right (_, R279BundleRootBirth _ _ _ row _) => cong isLifecycleAction (registrationRequest row)
      Right (_, R279BundleRootControl _ _ control _ row) =>
        trans (cong isLifecycleAction (controlRequest row)) (controlNonlife control)

    0 notPaper : isLifecycleAction (transitionAction (locatedTransition hit)) = False ->
      Not (PaperActivationStep (locatedTransition hit))
    notPaper noLife (PaperBeginStep request _) = absurd (trans (sym noLife) (cong isLifecycleAction request))
    notPaper noLife (PaperIterStep request _) = absurd (trans (sym noLife) (cong isLifecycleAction request))
    notPaper noLife (PaperFinishStep request _) = absurd (trans (sym noLife) (cong isLifecycleAction request))

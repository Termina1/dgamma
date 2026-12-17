module DGamma.R283AuthorityAfterContact

import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R267MappedCell
import DGamma.R280LeftNextCell
import DGamma.R281ReachedNextCells
import DGamma.R282OARequest
import DGamma.R259ActivationKind
import DGamma.R259ReadActivation
import DGamma.R264ControlRow
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R281ReachedLeftRefusal
import DGamma.R281ReachedOARefusal
import DGamma.R281ReplayReachedOACell

import DGamma.R281ReachedOASuccess
import DGamma.R281CarrySealedCursor
import DGamma.R281InspectReachedActivation
import DGamma.R281InspectReachedLeft
import DGamma.R281MeasureReachedContact

%default total
%unbound_implicits off

||| At a genuine directed contact, read the first missing native authority
||| from the already observed refusal. Retain the exact dispatch equation
||| and the verbatim later-guard payload; do not infer a refusal from an
||| independent check or guess which of the later guards is missing.
public export
0 r283AuthorityAfterContact :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source} ->
  (prior : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
  (request : R282OARequest leftBlock rightBlock) ->
  (images : R281ReachedNextCells prior (originalRoute request)) ->
  (why : R281ReachedOARefusal nameEq keyEq (mappedHit (reachedLeft images)) (mappedHit (reachedRight images)) rightOwner) ->
  (0 dispatched : r281ReplayReachedOACell prior (originalRoute request) images = Left why) ->
  (0 contact : S (locatedActionOrdinal (mappedHit (reachedLeft images))) = locatedActionOrdinal (mappedHit (reachedRight images))) ->
  (missing : Either (Either (PaperOrchestrationStep (locatedTransition (mappedHit (reachedRight images))))
      (Either (r259ReadActivation (transitionAction (locatedTransition (mappedHit (reachedRight images))))
                   (transitionTag (locatedTransition (mappedHit (reachedRight images)))) = Nothing)
        (PaperActivationStep (locatedTransition (mappedHit (reachedRight images))),
         Not (transitionActor (locatedTransition (mappedHit (reachedRight images))) = rightOwner))))
    (Either (R281ReachedLeftRefusal nameEq keyEq (locatedTransition (mappedHit (reachedLeft images))))
      (controlled : name ** action : Action name key value world error ** control : O19LocalControl controlled action **
        parent : Parent name ** (R264ControlRow nameEq keyEq parent controlled control (locatedTransition (mappedHit (reachedLeft images))),
          controlled = transitionActor (locatedTransition (mappedHit (reachedRight images)))))) **
    r281ReplayReachedOACell prior (originalRoute request) images = Left (Right missing))
r283AuthorityAfterContact _ _ _ (Left denied) _ contact = absurd (denied contact)
r283AuthorityAfterContact _ _ _ (Right missing) dispatched _ = (missing ** dispatched)

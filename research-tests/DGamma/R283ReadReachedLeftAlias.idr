module DGamma.R283ReadReachedLeftAlias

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
import DGamma.R264ControlRow
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R281ReachedLeftRefusal
import DGamma.R281InspectReachedLeft

%default total
%unbound_implicits off

||| Inspect the actual reached left row and its expected parent first.
||| If available, independently check the alias of its controlled name
||| with the actor of the actual right transition (not the block owners).
||| These local observations are not an equation for the full dispatcher.
public export
0 r283ReadReachedLeftAlias :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source} ->
  (prior : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
  (request : R282OARequest leftBlock rightBlock) ->
  (images : R281ReachedNextCells prior (originalRoute request)) ->
  Either (why : R281ReachedLeftRefusal nameEq keyEq (locatedTransition (mappedHit (reachedLeft images))) **
    r281InspectReachedLeft nameEq keyEq (originalLeftRole (originalRoute request))
    (replayAligned (cursorBundle prior)) (mappedHit (reachedLeft images)) = Left why)
    (controlled : name ** action : Action name key value world error ** control : O19LocalControl controlled action **
      parent : Parent name ** row : R264ControlRow nameEq keyEq parent controlled control (locatedTransition (mappedHit (reachedLeft images))) **
      (r281InspectReachedLeft nameEq keyEq (originalLeftRole (originalRoute request))
    (replayAligned (cursorBundle prior)) (mappedHit (reachedLeft images)) = Right (controlled ** action ** control ** parent ** row),
       (alias : Dec (controlled = transitionActor (locatedTransition (mappedHit (reachedRight images)))) **
         decEq @{nameEq} controlled (transitionActor (locatedTransition (mappedHit (reachedRight images)))) = alias)))
r283ReadReachedLeftAlias {name} {key} {world} {error} {value} {nameEq} {keyEq} prior request images =
  observe (r281InspectReachedLeft nameEq keyEq (originalLeftRole (originalRoute request))
    (replayAligned (cursorBundle prior)) (mappedHit (reachedLeft images))) Refl
  where
    0 observe : (verdict : Either (R281ReachedLeftRefusal nameEq keyEq (locatedTransition (mappedHit (reachedLeft images)))) (controlled : name ** action : Action name key value world error ** control : O19LocalControl controlled action **
      parent : Parent name ** R264ControlRow nameEq keyEq parent controlled control (locatedTransition (mappedHit (reachedLeft images))))) ->
      r281InspectReachedLeft nameEq keyEq (originalLeftRole (originalRoute request))
      (replayAligned (cursorBundle prior)) (mappedHit (reachedLeft images)) = verdict ->
      Either (why : R281ReachedLeftRefusal nameEq keyEq (locatedTransition (mappedHit (reachedLeft images))) **
      r281InspectReachedLeft nameEq keyEq (originalLeftRole (originalRoute request))
      (replayAligned (cursorBundle prior)) (mappedHit (reachedLeft images)) = Left why)
      (controlled : name ** action : Action name key value world error ** control : O19LocalControl controlled action **
      parent : Parent name ** row : R264ControlRow nameEq keyEq parent controlled control (locatedTransition (mappedHit (reachedLeft images))) **
      (r281InspectReachedLeft nameEq keyEq (originalLeftRole (originalRoute request))
      (replayAligned (cursorBundle prior)) (mappedHit (reachedLeft images)) = Right (controlled ** action ** control ** parent ** row),
       (alias : Dec (controlled = transitionActor (locatedTransition (mappedHit (reachedRight images)))) **
         decEq @{nameEq} controlled (transitionActor (locatedTransition (mappedHit (reachedRight images)))) = alias)))
    observe (Left why) exact = Left (why ** exact)
    observe (Right (controlled ** action ** control ** parent ** row)) exact =
      Right (controlled ** action ** control ** parent ** row ** (exact,
        (decEq @{nameEq} controlled (transitionActor (locatedTransition (mappedHit (reachedRight images)))) ** Refl)))

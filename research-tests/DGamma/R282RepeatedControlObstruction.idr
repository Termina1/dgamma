module DGamma.R282RepeatedControlObstruction

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19ExpandedControlActivationSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R236ReselectionGeometry
import DGamma.R259ReadActivation
import DGamma.R264ControlRow
import DGamma.R267MapCell
import DGamma.R267MappedCell
import DGamma.R280LeftNextCell
import DGamma.R281CarrySealedCursor
import DGamma.R281InspectReachedActivation
import DGamma.R281InspectReachedLeft
import DGamma.R281MapOriginalNextCells
import DGamma.R281MeasureReachedContact
import DGamma.R281ReachedLeftRefusal
import DGamma.R281ReachedNextCells
import DGamma.R281ReachedOARefusal
import DGamma.R281ReachedOASuccess
import DGamma.R281ReplayReachedOACell
import DGamma.R282OAOutcome
import DGamma.R282OARequest

import DGamma.CP5O19PhysicalOriginSpike
import DGamma.CP5O19SanctionedOpeningGuardSpike
import DGamma.R282ReadRequestPositions

import DGamma.R282SameOriginalControl
import DGamma.R282SuccessNeedsForeignActor

%default total
%unbound_implicits off

||| Repeating a physical control cannot turn an alias with the selected
||| right actor into a licensed crossing, even on a different reached
||| cursor. This blocks that requested passage, not every possible schedule.
public export
0 r282RepeatedControlObstruction :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source} ->
  (earlier, later : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
  (request, continued : R282OARequest leftBlock rightBlock) ->
  (firstImages : R281ReachedNextCells earlier (originalRoute request)) ->
  (laterImages : R281ReachedNextCells later (originalRoute continued)) ->
  (0 sameOffset : transitionCount (fst (leftNativeCut (originalRoute request))) =
                  transitionCount (fst (leftNativeCut (originalRoute continued)))) ->
  (0 collision : actionOwner (transitionAction (originalLeft request)) = rightOwner) ->
  Not (R281ReachedOASuccess later (mappedHit (reachedLeft laterImages)) (mappedHit (reachedRight laterImages)) rightOwner)
r282RepeatedControlObstruction {rightOwner} earlier later request continued firstImages laterImages sameOffset collision step =
  case r282SuccessNeedsForeignActor step of
    (_, _, _, foreignToOwner) => foreignToOwner
      (trans (sym (r282SameOriginalControl earlier later request continued firstImages laterImages sameOffset)) collision)

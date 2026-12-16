module DGamma.R282SameOriginalControl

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

%default total
%unbound_implicits off

||| Repeating the same physical left position fixes the controlled action
||| owner across different cursor histories. The proof compares physical
||| pulls in the original source, not the reached states or action labels.
public export
0 r282SameOriginalControl :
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
  actionOwner (transitionAction (originalLeft request)) = actionOwner (transitionAction (originalLeft continued))
r282SameOriginalControl {name} {key} {world} {error} {value} {source} {leftBlock}
    earlier later request continued firstImages laterImages sameOffset =
  cong actionOwner (trans (sym (locatedAction firstOrigin))
    (trans (fst (o19SamePhysicalLabels
      (replace {p = \at => O19PhysicalAt (locatedTransition firstOrigin) at source} samePosition (o19LocatedPhysical firstOrigin))
      (o19LocatedPhysical laterOrigin))) (locatedAction laterOrigin)))
  where
    0 firstOrigin : LocatedActionOccurrence (transitionAction (originalLeft request)) source
    firstOrigin = replayActionOrigin (finiteDerivationOccurrenceCorrespondence (cursorDerivation earlier)) (mappedHit (reachedLeft firstImages))

    0 laterOrigin : LocatedActionOccurrence (transitionAction (originalLeft continued)) source
    laterOrigin = replayActionOrigin (finiteDerivationOccurrenceCorrespondence (cursorDerivation later)) (mappedHit (reachedLeft laterImages))

    0 samePosition : locatedActionOrdinal firstOrigin = locatedActionOrdinal laterOrigin
    samePosition = trans (fst (r282ReadRequestPositions earlier request firstImages))
      (trans (cong (transitionCount (prefixToBlockOpening leftBlock) +) sameOffset)
        (sym (fst (r282ReadRequestPositions later continued laterImages))))

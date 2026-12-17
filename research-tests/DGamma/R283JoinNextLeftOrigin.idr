module DGamma.R283JoinNextLeftOrigin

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
import DGamma.R247ControlPhase
import DGamma.R259ActivationKind
import DGamma.R259ReadActivation
import DGamma.R264ControlRow
import DGamma.R264RegistrationRow
import DGamma.R267MapCell
import DGamma.R267MappedCell
import DGamma.R279BodyOrchestrationAt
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

import DGamma.R282OARequests

import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5O19CartesianSitePlanSpike
import DGamma.R282SealedHop

import DGamma.R282AcceptedHistoryObligation
import DGamma.R282OriginJoinFromHistory
import DGamma.R282ReadRequestPositions

%default total
%unbound_implicits off

||| Read the next mapped left cell back through the preceding actual
||| successful request. Equal source offsets join just the left origins;
||| no right contact or authority follows from this equality alone.
public export
0 r283JoinNextLeftOrigin :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source} ->
  (0 readHead : R282AcceptedHistoryObligation) ->
  (prior : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
  (request : R282OARequest leftBlock rightBlock) ->
  (images : R281ReachedNextCells prior (originalRoute request)) ->
  (step : R281ReachedOASuccess prior (mappedHit (reachedLeft images)) (mappedHit (reachedRight images)) rightOwner) ->
  (0 actual : r281ReplayReachedOACell prior (originalRoute request) images = Right step) ->
  (following : R282OARequest leftBlock rightBlock) ->
  (itsImages : R281ReachedNextCells (nextCursor step) (originalRoute following)) ->
  (0 commonLeft : transitionCount (fst (leftNativeCut (originalRoute request))) =
    transitionCount (fst (leftNativeCut (originalRoute following)))) ->
  locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (DPair.fst (r282SealedHop step)))
    (mappedHit (reachedLeft itsImages))) = locatedActionOrdinal (mappedHit (reachedLeft images))
r283JoinNextLeftOrigin {leftBlock} readHead prior request images step actual following itsImages commonLeft =
  r282OriginJoinFromHistory prior (nextCursor step) (DPair.fst (r282SealedHop step))
    (mappedHit (reachedLeft images)) (mappedHit (reachedLeft itsImages))
    (readHead prior request images step actual)
    (trans (Builtin.fst (r282ReadRequestPositions prior request images))
      (trans (cong (\offset => transitionCount (prefixToBlockOpening leftBlock) + offset) commonLeft)
        (sym (Builtin.fst (r282ReadRequestPositions (nextCursor step) following itsImages)))))

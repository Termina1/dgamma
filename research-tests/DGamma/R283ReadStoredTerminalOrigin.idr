module DGamma.R283ReadStoredTerminalOrigin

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

import Data.List
import DGamma.CP5O19CartesianSitePlanSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.R282AcceptedSites
import DGamma.R282LastCursor
import DGamma.R282OAExecution
import DGamma.R282SealedHop

import DGamma.R282PullSiteOrdinals
import DGamma.R282ReadScriptOrigin
import DGamma.R282TraceSuccessfulPrefix

import DGamma.R282AcceptedHistoryObligation
import DGamma.R283StoredPrefix

%default total
%unbound_implicits off

||| Evaluate the composed site pullback on the terminal cursor's own
||| stored derivation. The exact dispatcher history bridge is an input.
public export
0 r283ReadStoredTerminalOrigin :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source} ->
  (0 readHead : R282AcceptedHistoryObligation) ->
  {n : Nat} -> {prior : O19ReachedCursor name key world error value protocol nameEq keyEq source} ->
  {requests : R282OARequests leftBlock rightBlock n} -> (run : R282OAExecution prior requests) ->
  {action : Action name key value world error} -> (hit : LocatedActionOccurrence action (cursorTrace (r282LastCursor run))) ->
  locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (cursorDerivation (r282LastCursor run))) hit) =
    r282PullSiteOrdinals (o19CrossingSites (cursorDerivation prior) ++ r282AcceptedSites run) (locatedActionOrdinal hit)
r283ReadStoredTerminalOrigin readHead {prior} run hit =
  case r283StoredPrefix readHead run of
    (tail ** (history, sites, _)) => trans
      (cong (\script => locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence script) hit)) history)
      (trans (r282ReadScriptOrigin (o19AppendFinite (cursorDerivation prior) tail) hit)
        (cong (\word => r282PullSiteOrdinals word (locatedActionOrdinal hit))
          (trans (o19AppendFiniteSites (cursorDerivation prior) tail)
            (cong (o19CrossingSites (cursorDerivation prior) ++) sites))))

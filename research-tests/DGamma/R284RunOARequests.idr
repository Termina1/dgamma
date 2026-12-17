module DGamma.R284RunOARequests

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R281ReachedOASuccess

import DGamma.R282OARequests

import DGamma.R284ObserveRequest
import DGamma.R284RequestOutcome
import DGamma.R281MapOriginalNextCells
import DGamma.R281ReachedNextCells
import DGamma.R282OARequest
import DGamma.R284CertifiedOA
import DGamma.R284ReplayReachedOA
import DGamma.R284OAExecution

import DGamma.CP5O19ExpandedControlActivationSpike
import DGamma.CP5O19ExpandedControlReplaySpike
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
import DGamma.R281MeasureReachedContact
import DGamma.R281ReachedLeftRefusal
import DGamma.R281ReachedOARefusal
import DGamma.CP5O19CartesianSitePlanSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.R282HopHistory

%default total
%unbound_implicits off

||| Interpret the given finite requests until exhausted or first refusal.
||| No caller-supplied successor cursor, tape, label, or branch decision.
public export
0 r284RunOARequests :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source} ->
  {n : Nat} -> (prior : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
  (requests : R282OARequests leftBlock rightBlock n) -> R284OAExecution prior requests
r284RunOARequests prior R282NoRequests = R284Finished
r284RunOARequests prior (R282MoreRequests request rest) =
  case r284ObserveRequest prior request of
    (images ** (readOwn, (Left refusal ** dispatched))) => R284Refused images readOwn refusal dispatched
    (images ** (readOwn, (Right certified ** dispatched))) => R284Accepted images readOwn certified dispatched
      (r284RunOARequests (nextCursor (DPair.fst certified)) rest)

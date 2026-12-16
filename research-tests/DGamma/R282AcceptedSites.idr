module DGamma.R282AcceptedSites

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

import DGamma.R282OAExecution

%default total
%unbound_implicits off

||| The physical cuts of the actual successful nodes, in execution order.
public export
0 r282AcceptedSites :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source} ->
  {n : Nat} -> {prior : O19ReachedCursor name key world error value protocol nameEq keyEq source} ->
  {requests : R282OARequests leftBlock rightBlock n} -> R282OAExecution prior requests -> List Nat
r282AcceptedSites {prior} R282Finished = []
r282AcceptedSites {prior} (R282Refused _ _ _ _) = []
r282AcceptedSites (R282Accepted images _ _ _ later) = locatedActionOrdinal (mappedHit (reachedLeft images)) :: r282AcceptedSites later

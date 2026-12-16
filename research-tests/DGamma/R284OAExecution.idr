module DGamma.R284OAExecution

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R267MappedCell
import DGamma.R280LeftNextCell
import DGamma.R281MapOriginalNextCells
import DGamma.R281ReachedNextCells
import DGamma.R281ReachedOARefusal
import DGamma.R281ReachedOASuccess
import DGamma.R284ReplayReachedOA
import DGamma.R284CertifiedOA
import DGamma.R282OARequest

import DGamma.R282OARequests

import DGamma.CP5O19ExpandedControlActivationSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R236ReselectionGeometry
import DGamma.R247ControlPhase
import DGamma.R259ActivationKind
import DGamma.R259ReadActivation
import DGamma.R264ControlRow
import DGamma.R264RegistrationRow
import DGamma.R267MapCell
import DGamma.R279BodyOrchestrationAt
import DGamma.R281CarrySealedCursor
import DGamma.R281InspectReachedActivation
import DGamma.R281InspectReachedLeft
import DGamma.R281MeasureReachedContact
import DGamma.R281ReachedLeftRefusal
import DGamma.CP5O19CartesianSitePlanSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.R282HopHistory
import DGamma.R284RequestOutcome

%default total
%unbound_implicits off

||| Structural result of a fixed request sequence. A step continues on
||| the exact returned cursor (including its tape, bundle and uniqueness).
||| Accepted heads own their literal singleton history. The first native
||| refusal ends the walk at its current head; the suffix is not tried.
public export
data R284OAExecution :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source} ->
  {n : Nat} -> O19ReachedCursor name key world error value protocol nameEq keyEq source ->
  R282OARequests leftBlock rightBlock n -> Type where
  R284Finished :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {protocol : RegistrationProtocol key value world error} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
    {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
    {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
    {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source} ->
    {prior : O19ReachedCursor name key world error value protocol nameEq keyEq source} ->
    R284OAExecution prior (R282NoRequests {leftBlock} {rightBlock})
  R284Refused :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {protocol : RegistrationProtocol key value world error} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
    {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
    {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
    {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source} ->
    {prior : O19ReachedCursor name key world error value protocol nameEq keyEq source} ->
    {n : Nat} -> {rest : R282OARequests leftBlock rightBlock n} ->
    {request : R282OARequest leftBlock rightBlock} ->
    (images : R281ReachedNextCells prior (originalRoute request)) ->
    (0 readOwn : r281MapOriginalNextCells prior (originalRoute request) = images) ->
    (refusal : R281ReachedOARefusal nameEq keyEq (mappedHit (reachedLeft images)) (mappedHit (reachedRight images)) rightOwner) ->
    (0 dispatched : r284ReplayReachedOA prior (originalRoute request) images = Left refusal) ->
    R284OAExecution prior (R282MoreRequests request rest)
  R284Accepted :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {protocol : RegistrationProtocol key value world error} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
    {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
    {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
    {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source} ->
    {prior : O19ReachedCursor name key world error value protocol nameEq keyEq source} ->
    {n : Nat} -> {rest : R282OARequests leftBlock rightBlock n} ->
    {request : R282OARequest leftBlock rightBlock} ->
    (images : R281ReachedNextCells prior (originalRoute request)) ->
    (0 readOwn : r281MapOriginalNextCells prior (originalRoute request) = images) ->
    (certified : R284CertifiedOA prior (mappedHit (reachedLeft images)) (mappedHit (reachedRight images)) rightOwner) ->
    (0 dispatched : r284ReplayReachedOA prior (originalRoute request) images = Right certified) ->
    R284OAExecution (nextCursor (DPair.fst certified)) rest -> R284OAExecution prior (R282MoreRequests request rest)

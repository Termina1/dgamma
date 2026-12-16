module DGamma.R282OAExecution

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

%default total
%unbound_implicits off

||| Structural result of a fixed request sequence. A step continues on
||| the exact returned cursor (including its tape, bundle and uniqueness).
||| A refusal ends the walk at its current head; the suffix is not tried.
public export
data R282OAExecution :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source} ->
  {n : Nat} -> O19ReachedCursor name key world error value protocol nameEq keyEq source ->
  R282OARequests leftBlock rightBlock n -> Type where
  R282Finished :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {protocol : RegistrationProtocol key value world error} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
    {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
    {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
    {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source} ->
    {prior : O19ReachedCursor name key world error value protocol nameEq keyEq source} ->
    R282OAExecution prior (R282NoRequests {leftBlock} {rightBlock})
  R282Refused :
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
    (0 dispatched : r281ReplayReachedOACell prior (originalRoute request) images = Left refusal) ->
    R282OAExecution prior (R282MoreRequests request rest)
  R282Accepted :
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
    (step : R281ReachedOASuccess prior (mappedHit (reachedLeft images)) (mappedHit (reachedRight images)) rightOwner) ->
    (0 dispatched : r281ReplayReachedOACell prior (originalRoute request) images = Right step) ->
    R282OAExecution (nextCursor step) rest -> R282OAExecution prior (R282MoreRequests request rest)

module DGamma.R284AcceptedRequest

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R267MappedCell
import DGamma.R280LeftNextCell
import DGamma.R281MapOriginalNextCells
import DGamma.R281ReachedNextCells
import DGamma.R281ReachedOASuccess
import DGamma.R282OARequest
import DGamma.R284CertifiedOA
import DGamma.R284ReplayReachedOA

import DGamma.R259ActivationKind
import DGamma.R259ReadActivation
import DGamma.R264ControlRow
import DGamma.R281ReachedLeftRefusal
import DGamma.R281ReachedOARefusal
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianSitePlanSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.R282HopHistory

import DGamma.Metatheory
import DGamma.Coeffects
import DGamma.R278ExactOccurrenceSplit

%default total
%unbound_implicits off

||| An entry point for scheduling after a genuine certified dispatch.
||| The map and `Right` equations exclude an off-the-shelf cursor.
public export
0 R284AcceptedRequest :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source} ->
  (prior : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
  (request : R282OARequest leftBlock rightBlock) -> Type
R284AcceptedRequest {rightOwner} prior request =
  (images : R281ReachedNextCells prior (originalRoute request) **
    certified : R284CertifiedOA prior (mappedHit (reachedLeft images)) (mappedHit (reachedRight images)) rightOwner **
      (r281MapOriginalNextCells prior (originalRoute request) = images,
       r284ReplayReachedOA prior (originalRoute request) images = Right certified))

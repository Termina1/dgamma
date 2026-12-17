module DGamma.R284ObserveRequest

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
import DGamma.R282HopHistory
import DGamma.R284CertifiedOA
import DGamma.CP5O19ExpandedControlActivationSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R236ReselectionGeometry
import DGamma.R259ReadActivation
import DGamma.R264ControlRow
import DGamma.R267MapCell
import DGamma.R281CarrySealedCursor
import DGamma.R281InspectReachedActivation
import DGamma.R281InspectReachedLeft
import DGamma.R281MeasureReachedContact
import DGamma.R281ReachedLeftRefusal
import DGamma.CP5O19CartesianSitePlanSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.R284ReplayReachedOA
import DGamma.R284RequestOutcome
import DGamma.R282OARequest

%default total
%unbound_implicits off

||| Read the two physical images once, then dispatch once on them. Both
||| observations belong to the incoming cursor and the original request.
public export
0 r284ObserveRequest :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source} ->
  (prior : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
  (request : R282OARequest leftBlock rightBlock) ->
  (images : R281ReachedNextCells prior (originalRoute request) **
    (r281MapOriginalNextCells prior (originalRoute request) = images,
      (observed : R284RequestOutcome prior request images **
        r284ReplayReachedOA prior (originalRoute request) images = observed)))
r284ObserveRequest prior request = read (r281MapOriginalNextCells prior (originalRoute request)) Refl
  where
    0 read : (images : R281ReachedNextCells prior (originalRoute request)) ->
      r281MapOriginalNextCells prior (originalRoute request) = images ->
      (sameImages : R281ReachedNextCells prior (originalRoute request) **
        (r281MapOriginalNextCells prior (originalRoute request) = sameImages,
          (observed : R284RequestOutcome prior request sameImages **
            r284ReplayReachedOA prior (originalRoute request) sameImages = observed)))
    read images exact = (images ** (exact, (r284ReplayReachedOA prior (originalRoute request) images ** Refl)))

module DGamma.R282TraceSuccessfulPrefix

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

%default total
%unbound_implicits off

||| Compose exactly the successive native sealed nodes, stopping before
||| any refused request. The script starts at the given cursor and ends
||| on the literal terminal tape, with one crossing per accepted request.
public export
0 r282TraceSuccessfulPrefix :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source} ->
  {n : Nat} -> {prior : O19ReachedCursor name key world error value protocol nameEq keyEq source} ->
  {requests : R282OARequests leftBlock rightBlock n} -> (run : R282OAExecution prior requests) ->
  (trace : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq
     (cursorTrace prior) (cursorTrace (r282LastCursor run)) **
    (o19CrossingSites trace = r282AcceptedSites run,
     finiteAdjacentSwapNodeCount trace = length (r282AcceptedSites run)))
r282TraceSuccessfulPrefix R282Finished = (FiniteAdjacentSwapDone ** (Refl, Refl))
r282TraceSuccessfulPrefix (R282Refused _ _ _ _) = (FiniteAdjacentSwapDone ** (Refl, Refl))
r282TraceSuccessfulPrefix (R282Accepted images _ step _ later) =
  case r282SealedHop step of
    (one ** (site, single, _)) => case r282TraceSuccessfulPrefix later of
      (rest ** (sites, count)) => (o19AppendFinite one rest **
        (trans (o19AppendFiniteSites one rest)
          (trans (cong (\sitesBefore => sitesBefore ++ o19CrossingSites rest) site)
            (cong (locatedActionOrdinal (mappedHit (reachedLeft images)) ::) sites)),
         trans (o19AppendFiniteCount one rest) (cong2 (+) single count)))

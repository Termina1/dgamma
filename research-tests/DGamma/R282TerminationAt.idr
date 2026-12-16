module DGamma.R282TerminationAt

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

import Data.Fin
import DGamma.R282RequestAt

%default total
%unbound_implicits off

||| Factor the exact termination payload away from structural induction.
||| A refusal retains the actual cursor's map and dispatch equations.
public export
0 R282TerminationAt :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source} ->
  {n : Nat} -> O19ReachedCursor name key world error value protocol nameEq keyEq source ->
  R282OARequests leftBlock rightBlock n -> Nat -> Type
R282TerminationAt {nameEq} {keyEq} {rightOwner} {n} last requests accepted =
  Either (accepted = n)
    (position : Fin n ** images : R281ReachedNextCells last (originalRoute (r282RequestAt position requests)) **
     refusal : R281ReachedOARefusal nameEq keyEq (mappedHit (reachedLeft images)) (mappedHit (reachedRight images)) rightOwner **
       (finToNat position = accepted,
        r281MapOriginalNextCells last (originalRoute (r282RequestAt position requests)) = images,
        r281ReplayReachedOACell last (originalRoute (r282RequestAt position requests)) images = Left refusal))

module DGamma.R292MeasureRefinedStop

import Data.List
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19CartesianSitePlanSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R259ActivationKind
import DGamma.R259ReadActivation
import DGamma.R264ControlRow
import DGamma.R279BodyOrchestrationAt
import DGamma.R281ReachedLeftRefusal
import DGamma.R281ReachedOARefusal
import DGamma.R281ReachedOASuccess
import DGamma.R282HopHistory
import DGamma.R284CertifiedOA
import DGamma.R285PendingLeft
import DGamma.R285PhysicalAttempt
import DGamma.R285ReplayPhysicalOA
import DGamma.R285StoredOrdinal
import DGamma.R285TryPhysical
import DGamma.R286VetoAtOffset
import DGamma.R288OriginalPaperAt
import DGamma.R289FirstOrchestration
import DGamma.R289TerminalRefusal
import DGamma.R290RefineStoppedSweep
import DGamma.R292MeasuredStopAt
import DGamma.R292MeasureStoppedSite

%default total
%unbound_implicits off

||| Use the checked R290 refinement as the only reader of the physical
||| attempt. Add a site to the returned in-range hit, keeping the charge
||| and transporting both observations by its exact attempt equation.
public export
0 r292MeasureRefinedStop :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, final, a, b : SystemState name key value world error} -> {source : Transitions first final} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {leftCell : Transition a b} ->
  AlignedTransitions name key world error value nameEq keyEq source ->
  (prior : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
  (role : R279BodyOrchestrationAt leftBlock leftCell) -> (pending : R285PendingLeft prior role) ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source) ->
  (spent : Nat) -> All (R288OriginalPaperAt block) (iterateN spent S (transitionCount (traceBeforeBlock block))) ->
  (unused : Nat ** (spent + S unused = actorBlockTransitionCount block,
    (attempt : R285PhysicalAttempt prior (pendingHit pending) block **
      (r285TryPhysical prior role pending block = attempt,
       R286VetoAtOffset {prior} {left = pendingHit pending} {rightBlock = block} spent attempt,
       (R289TerminalRefusal prior role (pendingHit pending) block attempt,
        R289FirstOrchestration prior (pendingHit pending) block spent attempt))))) ->
  R292MeasuredStopAt prior role pending block spent
r292MeasureRefinedStop {nameEq} {keyEq} aligned prior role pending block spent roster
    stop@(unused ** (charge, (attempt ** (outer, veto, (refusal, _))))) =
  case r290RefineStoppedSweep prior role pending block spent stop of
    (request ** right ** near ** offset ** bounded ** originAt ** outcome **
        (readback, measured, positive, notPaper, (rightRole ** native))) =>
      MkR292MeasuredStopAt request right near offset bounded originAt outcome (trans outer readback)
        (replace {p = R286VetoAtOffset {prior} {left = pendingHit pending} {rightBlock = block} spent} readback veto)
        (replace {p = R289TerminalRefusal prior role (pendingHit pending) block} readback refusal)
        rightRole unused
        (r292MeasureStoppedSite nameEq keyEq aligned prior right block rightRole offset spent unused charge roster
          measured positive bounded originAt notPaper native)

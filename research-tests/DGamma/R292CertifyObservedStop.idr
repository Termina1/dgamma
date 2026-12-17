module DGamma.R292CertifyObservedStop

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
import DGamma.CP5UniqueRawNameInsertions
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
import DGamma.R285StoredOrdinal
import DGamma.R285TryPhysical
import DGamma.R286VetoAtOffset
import DGamma.R288OriginalPaperAt
import DGamma.R289FirstOrchestration
import DGamma.R289TerminalRefusal
import DGamma.R292CertifiedReportStop
import DGamma.R292MeasuredStopAt
import DGamma.R292MeasureRefinedStop
import DGamma.R292ReadStoppedCoreRows
import DGamma.R292StoppedCoreSite

%default total
%unbound_implicits off

||| Compose the measured-stop and native-row consumers on an already
||| observed charged report stop. No selection or sweep is run here.
public export
0 r292CertifyObservedStop :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {leftOwner, rightOwner : name} ->
  {first, final, a, b : SystemState name key value world error} -> (source : Transitions first final) ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {leftCell : Transition a b} ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  (0 unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (prior : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
  (role : R279BodyOrchestrationAt leftBlock leftCell) -> (pending : R285PendingLeft prior role) ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source) ->
  (spent : Nat) -> All (R288OriginalPaperAt block) (iterateN spent S (transitionCount (traceBeforeBlock block))) ->
  (stop : (unused : Nat ** (spent + S unused = actorBlockTransitionCount block,
    (attempt : R285PhysicalAttempt prior (pendingHit pending) block **
      (r285TryPhysical prior role pending block = attempt,
       R286VetoAtOffset {prior} {left = pendingHit pending} {rightBlock = block} spent attempt,
       (R289TerminalRefusal prior role (pendingHit pending) block attempt,
        R289FirstOrchestration prior (pendingHit pending) block spent attempt)))))) ->
  R292CertifiedReportStop prior role pending block spent (DPair.fst stop)
r292CertifyObservedStop nameEq keyEq protocol source bundle unique prior role pending block spent roster stop =
  keep (r292MeasureRefinedStop (replayAligned bundle) prior role pending block spent roster stop)
    (Builtin.fst (DPair.snd stop))
  where
    0 keep : (packet : R292MeasuredStopAt prior role pending block spent) ->
      spent + S (DPair.fst stop) = actorBlockTransitionCount block ->
      R292CertifiedReportStop prior role pending block spent (DPair.fst stop)
    keep packet charged = MkR292CertifiedReportStop packet
      (successorEqualityInjective (plusLeftCancel spent (S (stoppedUnused packet)) (S (DPair.fst stop))
        (trans (stopCharge (stoppedSite packet)) (sym charged))))
      (r292ReadStoppedCoreRows nameEq keyEq protocol source bundle unique prior (stoppedHit packet) block
        (measuredRightRole packet) (stoppedSite packet))

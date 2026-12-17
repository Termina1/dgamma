module DGamma.R292MeasuredStopAt

import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19ExpandedControlReplaySpike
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
import DGamma.R289TerminalRefusal
import DGamma.R292StoppedCoreSite

%default total
%unbound_implicits off

||| Keep the measured hit and site with the real two observations.
||| The observation is already elaborated to a particular in-range hit;
||| this is not a family that dispatches over arbitrary physical attempts.
public export
record R292MeasuredStopAt
  {name, key, world, error : Type} {value : key -> Type}
  {protocol : RegistrationProtocol key value world error}
  {nameEq : DecEq name} {keyEq : DecEq key} {leftOwner, rightOwner : name}
  {first, final, a, b : SystemState name key value world error} {source : Transitions first final}
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source}
  {leftCell : Transition a b}
  (prior : O19ReachedCursor name key world error value protocol nameEq keyEq source)
  (role : R279BodyOrchestrationAt leftBlock leftCell)
  (pending : R285PendingLeft prior role)
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source)
  (spent : Nat) where
  constructor MkR292MeasuredStopAt
  stoppedRequest : Action name key value world error
  stoppedHit : LocatedActionOccurrence stoppedRequest (cursorTrace prior)
  0 stoppedNear : locatedActionOrdinal stoppedHit = S (locatedActionOrdinal (pendingHit pending))
  stoppedOffset : Nat
  0 stoppedBound : LT stoppedOffset (actorBlockTransitionCount block)
  0 stoppedOriginAt : transitionCount (traceBeforeBlock block) + stoppedOffset = r285StoredOrdinal prior stoppedHit
  stoppedOutcome : Either (R281ReachedOARefusal nameEq keyEq (pendingHit pending) stoppedHit rightOwner)
    (R284CertifiedOA prior (pendingHit pending) stoppedHit rightOwner)
  0 outerObservation : r285TryPhysical prior role pending block =
    Right (stoppedRequest ** stoppedHit ** (stoppedNear, Right (stoppedOffset ** (stoppedBound, stoppedOriginAt, stoppedOutcome))))
  0 originalVeto : R286VetoAtOffset {prior} {left = pendingHit pending} {rightBlock = block} spent
    (Right (stoppedRequest ** stoppedHit ** (stoppedNear, Right (stoppedOffset ** (stoppedBound, stoppedOriginAt, stoppedOutcome)))))
  0 innerObservation : R289TerminalRefusal prior role (pendingHit pending) block
    (Right (stoppedRequest ** stoppedHit ** (stoppedNear, Right (stoppedOffset ** (stoppedBound, stoppedOriginAt, stoppedOutcome)))))
  measuredRightRole : R279BodyOrchestrationAt block (locatedTransition
    (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (cursorDerivation prior)) stoppedHit))
  stoppedUnused : Nat
  0 stoppedSite : R292StoppedCoreSite prior stoppedHit block measuredRightRole stoppedOffset spent stoppedUnused

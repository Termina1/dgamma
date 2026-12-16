module DGamma.R292ReadLiteralRefusal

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
import DGamma.R289TerminalRefusal
import DGamma.R292MeasuredStopAt

%default total
%unbound_implicits off

||| Expose the exact inner refusal of the already measured site. The
||| only case read is its local outcome, not the outer attempt sum.
||| Both equations name the same refusal and the same reached pair.
public export
0 r292ReadLiteralRefusal :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, final, a, b : SystemState name key value world error} -> {source : Transitions first final} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {leftCell : Transition a b} ->
  (prior : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
  (role : R279BodyOrchestrationAt leftBlock leftCell) -> (pending : R285PendingLeft prior role) ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source) ->
  {spent : Nat} -> (packet : R292MeasuredStopAt prior role pending block spent) ->
  (reason : R281ReachedOARefusal nameEq keyEq (pendingHit pending) (stoppedHit packet) rightOwner **
    (stoppedOutcome packet = Left reason,
     r285TryPhysical prior role pending block = Right (stoppedRequest packet ** stoppedHit packet **
       (stoppedNear packet, Right (stoppedOffset packet ** (stoppedBound packet, stoppedOriginAt packet, Left reason)))),
     r285ReplayPhysicalOA prior role rightOwner (pendingHit pending) (stoppedHit packet) = Left reason))
r292ReadLiteralRefusal {nameEq} {keyEq} {rightOwner} prior role pending block packet =
  readOutcome (stoppedOutcome packet) Refl (innerObservation packet)
  where
    0 reframe : Either (R281ReachedOARefusal nameEq keyEq (pendingHit pending) (stoppedHit packet) rightOwner)
      (R284CertifiedOA prior (pendingHit pending) (stoppedHit packet) rightOwner) ->
      R285PhysicalAttempt prior (pendingHit pending) block
    reframe seen = Right (stoppedRequest packet ** stoppedHit packet ** (stoppedNear packet,
      Right (stoppedOffset packet ** (stoppedBound packet, stoppedOriginAt packet, seen))))

    0 readOutcome :
      (seen : Either (R281ReachedOARefusal nameEq keyEq (pendingHit pending) (stoppedHit packet) rightOwner)
        (R284CertifiedOA prior (pendingHit pending) (stoppedHit packet) rightOwner)) ->
      (0 exact : stoppedOutcome packet = seen) ->
      R289TerminalRefusal prior role (pendingHit pending) block (reframe seen) ->
      (reason : R281ReachedOARefusal nameEq keyEq (pendingHit pending) (stoppedHit packet) rightOwner **
        (stoppedOutcome packet = Left reason,
         r285TryPhysical prior role pending block = reframe (Left reason),
         r285ReplayPhysicalOA prior role rightOwner (pendingHit pending) (stoppedHit packet) = Left reason))
    readOutcome (Right _) _ no = void no
    readOutcome (Left (Left _)) _ no = void no
    readOutcome (Left (Right reason)) exact inner =
      (Right reason ** (exact, trans (outerObservation packet) (cong reframe exact), inner))

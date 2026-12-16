module DGamma.R290RefineStoppedSweep

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R279BodyOrchestrationAt
import DGamma.R281ReachedOARefusal
import DGamma.R284CertifiedOA
import DGamma.R285PendingLeft
import DGamma.R285PhysicalAttempt
import DGamma.R285StoredOrdinal
import DGamma.R285TryPhysical
import DGamma.R286VetoAtOffset
import DGamma.R289FirstOrchestration
import DGamma.R289TerminalRefusal
import DGamma.R290FirstRightNativeRole
import DGamma.R290NativeRoleAt

%default total
%unbound_implicits off

||| Consume the negative arm of the control report produced at the
||| selected boundary. The original slot equation, observed dispatch,
||| and local refusal stay in that packet. The added right native role
||| is indexed by the very attempt projected from it.
public export
0 r290RefineStoppedSweep :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, sourceLast, a, b : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {edge : Transition a b} ->
  (prior : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
  (role : R279BodyOrchestrationAt leftBlock edge) -> (pending : R285PendingLeft prior role) ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source) ->
  (spent : Nat) ->
  (stop : (unused : Nat ** (spent + S unused = actorBlockTransitionCount block,
    (attempt : R285PhysicalAttempt prior (pendingHit pending) block **
      (r285TryPhysical prior role pending block = attempt,
       R286VetoAtOffset {prior} {left = pendingHit pending} {rightBlock = block} spent attempt,
       (R289TerminalRefusal prior role (pendingHit pending) block attempt,
        R289FirstOrchestration prior (pendingHit pending) block spent attempt)))))) ->
  (request : Action name key value world error ** right : LocatedActionOccurrence request (cursorTrace prior) **
   near : locatedActionOrdinal right = S (locatedActionOrdinal (pendingHit pending)) ** offset : Nat **
   bounded : LT offset (actorBlockTransitionCount block) **
   originAt : transitionCount (traceBeforeBlock block) + offset = r285StoredOrdinal prior right **
   outcome : Either (R281ReachedOARefusal nameEq keyEq (pendingHit pending) right rightOwner)
     (R284CertifiedOA prior (pendingHit pending) right rightOwner) **
   (DPair.fst (Builtin.snd (DPair.snd stop)) = Right (request ** right ** (near, Right (offset ** (bounded, originAt, outcome)))),
    offset = spent, LT Z offset, Not (PaperActivationStep (locatedTransition right)),
    (roleAt : R279BodyOrchestrationAt block (locatedTransition
      (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (cursorDerivation prior)) right)) **
     R290NativeRoleAt (orchestrationOrigin roleAt))))
r290RefineStoppedSweep prior role pending block spent (_ ** (_, (attempt ** (_, _, (_, firstRole))))) =
  r290FirstRightNativeRole prior (pendingHit pending) block spent attempt firstRole

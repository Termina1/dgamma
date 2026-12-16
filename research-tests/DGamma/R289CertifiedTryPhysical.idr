module DGamma.R289CertifiedTryPhysical

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R273TestBlockRange
import DGamma.R279BodyOrchestrationAt
import DGamma.R281ReachedOARefusal
import DGamma.R284CertifiedOA
import DGamma.R284PhysicalSuccessor
import DGamma.R285PendingLeft
import DGamma.R285PhysicalAttempt
import DGamma.R285ReplayPhysicalOA
import DGamma.R285StoredOrdinal
import DGamma.R289PhysicalReadback

%default total
%unbound_implicits off

||| Inspect the physical head and test its original block coordinate.
||| At an in-range hit observe the literal replay once. Keep its result
||| verbatim (refusal or seal) and index the readback by the emitted value.
public export
0 r289CertifiedTryPhysical :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, sourceLast, l0, l1 : SystemState name key value world error} ->
  {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {leftCell : Transition l0 l1} ->
  (prior : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
  (role : R279BodyOrchestrationAt leftBlock leftCell) ->
  (pending : R285PendingLeft prior role) ->
  (rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source) ->
  (attempt : R285PhysicalAttempt prior (pendingHit pending) rightBlock **
    R289PhysicalReadback prior role (pendingHit pending) rightBlock attempt)
r289CertifiedTryPhysical {name} {key} {world} {error} {value} {nameEq} {keyEq} {rightOwner} prior role pending rightBlock =
  case r284PhysicalSuccessor (pendingHit pending) of
    Left tapeEnd => (Left tapeEnd ** ())
    Right (action ** right ** adjacent) =>
      case r273TestBlockRange rightBlock (r285StoredOrdinal prior right) of
        Left outside => (Right (action ** right ** (adjacent, Left outside)) ** ())
        Right (offset ** (bounded, originalAt)) =>
          recordInner action right adjacent offset bounded originalAt
            (r285ReplayPhysicalOA prior role rightOwner (pendingHit pending) right) Refl
  where
    0 recordInner :
      (action : Action name key value world error) ->
      (right : LocatedActionOccurrence action (cursorTrace prior)) ->
      (adjacent : locatedActionOrdinal right = S (locatedActionOrdinal (pendingHit pending))) ->
      (offset : Nat) -> (bounded : LTE (S offset) (actorBlockTransitionCount rightBlock)) ->
      (originalAt : transitionCount (traceBeforeBlock rightBlock) + offset = r285StoredOrdinal prior right) ->
      (inner : Either (R281ReachedOARefusal nameEq keyEq (pendingHit pending) right rightOwner)
                      (R284CertifiedOA prior (pendingHit pending) right rightOwner)) ->
      (0 observed : r285ReplayPhysicalOA prior role rightOwner (pendingHit pending) right = inner) ->
      (attempt : R285PhysicalAttempt prior (pendingHit pending) rightBlock **
        R289PhysicalReadback prior role (pendingHit pending) rightBlock attempt)
    recordInner action right adjacent offset bounded originalAt inner observed =
      (Right (action ** right ** (adjacent, Right (offset ** (bounded, originalAt, inner)))) ** observed)

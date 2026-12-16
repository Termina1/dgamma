module DGamma.R288AssessTerminalAttempt

import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R259ActivationKind
import DGamma.R259ReadActivation
import DGamma.R264ControlRow
import DGamma.R281InspectReachedActivation
import DGamma.R281ReachedLeftRefusal
import DGamma.R281ReachedOARefusal
import DGamma.R281ReachedOASuccess
import DGamma.R282HopHistory
import DGamma.R284CertifiedOA
import DGamma.R279BodyOrchestrationAt
import DGamma.R285OriginalRoleHit
import DGamma.R285PendingLeft
import DGamma.R285PhysicalAttempt
import DGamma.R285ReplayPhysicalOA
import DGamma.R285Sweep
import DGamma.R285SweepLast
import DGamma.R285SweepSites
import DGamma.R286InitialPending
import DGamma.R286VetoAtOffset
import DGamma.R287RoleControlAt
import DGamma.R288IdentityControlInner
import DGamma.R288OriginalRightGuard
import DGamma.R288TerminalReadback

%default total
%unbound_implicits off

||| Assess only the refined R286 local stop at spent. The right hit is
||| the very dependent hit of that value. Even an inner seal does not
||| rewrite away, or claim to explain, the outer observed refusal.
public export
0 r288AssessTerminalAttempt :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner, controlled : name} ->
  {first, sourceLast, l0, l1 : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {leftCell : Transition l0 l1} ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (0 unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (role : R279BodyOrchestrationAt leftBlock leftCell) ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source) ->
  S (locatedActionOrdinal (r285OriginalRoleHit role)) = transitionCount (traceBeforeBlock block) ->
  (run : R285Sweep role block (actorBlockTransitionCount block)
    (o19InitialCursor nameEq keyEq protocol source bundle unique) (r286InitialPending bundle unique role)) ->
  {action : Action name key value world error} -> {expected : Parent name} -> (control : O19LocalControl controlled action) ->
  (row : R264ControlRow nameEq keyEq expected controlled control leftCell) ->
  R287RoleControlAt (orchestrationOrigin role) expected control row ->
  (attempt : R285PhysicalAttempt (DPair.fst (r285SweepLast run)) (pendingHit (DPair.snd (r285SweepLast run))) block) ->
  R286VetoAtOffset {prior = DPair.fst (r285SweepLast run)} {left = pendingHit (DPair.snd (r285SweepLast run))}
    {rightBlock = block} (length (r285SweepSites run)) attempt ->
  R288TerminalReadback (DPair.fst (r285SweepLast run)) role (pendingHit (DPair.snd (r285SweepLast run))) block attempt
r288AssessTerminalAttempt {name} {key} {world} {error} {value} {protocol} {nameEq} {keyEq} {leftOwner} {rightOwner} {source} {leftCell}
    bundle unique role block contact run control row authentic attempt stop =
  read (DPair.fst (r285SweepLast run)) (pendingHit (DPair.snd (r285SweepLast run)))
    (\right, adjacent, accepted => r288IdentityControlInner bundle unique role block contact run control row authentic right adjacent accepted)
    (length (r285SweepSites run)) attempt stop
  where
    0 read :
      (prior : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
      (left : LocatedActionOccurrence (transitionAction leftCell) (cursorTrace prior)) ->
      (0 certify : {request : Action name key value world error} -> (right : LocatedActionOccurrence request (cursorTrace prior)) ->
        locatedActionOrdinal right = S (locatedActionOrdinal left) ->
        (accepted : (PaperActivationStep (locatedTransition right), transitionActor (locatedTransition right) = rightOwner) **
          r281InspectReachedActivation nameEq rightOwner (locatedTransition right) = Right accepted) ->
        (seal : R284CertifiedOA prior left right rightOwner ** r285ReplayPhysicalOA prior role rightOwner left right = Right seal)) ->
      (spent : Nat) -> (seen : R285PhysicalAttempt prior left block) ->
      R286VetoAtOffset {prior} {left} {rightBlock = block} spent seen -> R288TerminalReadback prior role left block seen
    read _ _ _ _ (Left _) no = no
    read _ _ _ _ (Right (_ ** _ ** (_, Left _))) no = no
    read _ _ _ _ (Right (_ ** _ ** (_, Right (_ ** (_, _, Right _))))) no = no
    read _ _ _ _ (Right (_ ** _ ** (_, Right (_ ** (_, _, Left (Left _)))))) no = no
    read prior _ certify _ (Right (_ ** right ** (adjacent, Right (offset ** (bound, at, Left (Right _)))))) _ =
      case r288OriginalRightGuard {leftOwner} bundle prior block right offset bound at of
        Left orchestration => Left orchestration
        Right accepted => Right (accepted, certify right adjacent accepted)

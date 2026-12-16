module DGamma.R288IdentityTerminalReadback

import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19CartesianSitePlanSpike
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
import DGamma.R285StoredOrdinal
import DGamma.R285Sweep
import DGamma.R285SweepLast
import DGamma.R285SweepSites
import DGamma.R285TryPhysical
import DGamma.R286ExactOriginalScope
import DGamma.R286InitialPending
import DGamma.R286VetoAtOffset
import DGamma.R287RoleControlAt
import DGamma.R288AssessTerminalAttempt
import DGamma.R288TerminalReadback

%default total
%unbound_implicits off

||| Read back the unchanged R286 scope result for an authentic original
||| control. Keep the serial prefix and literal outer equation. In the
||| blocked arm inspect its own hit, without identifying outer and inner
||| dispatch outcomes or upgrading a stop to another successful hop.
public export
0 r288IdentityTerminalReadback :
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
  (map (\site => Builtin.snd (Builtin.snd site)) (r285SweepSites run) =
     iterateN (length (r285SweepSites run)) S (transitionCount (traceBeforeBlock block)),
   Either (length (r285SweepSites run) = actorBlockTransitionCount block)
     (unused : Nat ** (length (r285SweepSites run) + S unused = actorBlockTransitionCount block,
       (attempt : R285PhysicalAttempt (DPair.fst (r285SweepLast run)) (pendingHit (DPair.snd (r285SweepLast run))) block **
         (r285TryPhysical (DPair.fst (r285SweepLast run)) role (DPair.snd (r285SweepLast run)) block = attempt,
          R286VetoAtOffset {prior = DPair.fst (r285SweepLast run)}
            {left = pendingHit (DPair.snd (r285SweepLast run))} {rightBlock = block} (length (r285SweepSites run)) attempt,
          R288TerminalReadback (DPair.fst (r285SweepLast run)) role (pendingHit (DPair.snd (r285SweepLast run))) block attempt)))))
r288IdentityTerminalReadback bundle unique role block contact run control row authentic =
  case r286ExactOriginalScope bundle unique role block contact run of
    (serial, Left complete) => (serial, Left complete)
    (serial, Right (unused ** (charged, (attempt ** (observed, veto))))) =>
      (serial, Right (unused ** (charged, (attempt ** (observed, veto,
        r288AssessTerminalAttempt bundle unique role block contact run control row authentic attempt veto)))))

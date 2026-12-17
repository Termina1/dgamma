module DGamma.R289FullWidthOrFirstOrchestration

import Data.List
import Data.List.Quantifiers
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
import DGamma.R286InitialPending
import DGamma.R286VetoAtOffset
import DGamma.R287RoleControlAt
import DGamma.R288IdentityPaperRoster
import DGamma.R288IdentityTerminalReadback
import DGamma.R288OriginalPaperAt
import DGamma.R288TerminalReadback
import DGamma.R289ClassifyCertifiedTerminal
import DGamma.R289FirstOrchestration
import DGamma.R289TerminalRefusal

%default total
%unbound_implicits off

||| On the original identity-seeded run of an authentic control, keep
||| the exact successful prefix and its original owned-paper roster.
||| If the width is not spent, the genuine terminal attempt refuses at
||| its first unspent original slot, which is strict orchestration.
public export
0 r289FullWidthOrFirstOrchestration :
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
   All (R288OriginalPaperAt block)
     (iterateN (length (r285SweepSites run)) S (transitionCount (traceBeforeBlock block))),
   Either (length (r285SweepSites run) = actorBlockTransitionCount block)
     (unused : Nat ** (length (r285SweepSites run) + S unused = actorBlockTransitionCount block,
       (attempt : R285PhysicalAttempt (DPair.fst (r285SweepLast run)) (pendingHit (DPair.snd (r285SweepLast run))) block **
         (r285TryPhysical (DPair.fst (r285SweepLast run)) role (DPair.snd (r285SweepLast run)) block = attempt,
          R286VetoAtOffset {prior = DPair.fst (r285SweepLast run)}
            {left = pendingHit (DPair.snd (r285SweepLast run))} {rightBlock = block} (length (r285SweepSites run)) attempt,
          (R289TerminalRefusal (DPair.fst (r285SweepLast run)) role (pendingHit (DPair.snd (r285SweepLast run))) block attempt,
           R289FirstOrchestration (DPair.fst (r285SweepLast run)) (pendingHit (DPair.snd (r285SweepLast run))) block
             (length (r285SweepSites run)) attempt))))))
r289FullWidthOrFirstOrchestration {name} {key} {world} {error} {value} {protocol} {nameEq} {keyEq} {source} {leftCell}
    bundle unique role block contact run control row authentic =
  case r288IdentityTerminalReadback bundle unique role block contact run control row authentic of
    (serial, Left complete) => (serial, r288IdentityPaperRoster bundle unique role block contact run, Left complete)
    (serial, Right (unused ** (charged, (attempt ** (observed, veto, readback))))) =>
      (serial, r288IdentityPaperRoster bundle unique role block contact run,
        Right (unused ** (charged, (attempt ** (observed, veto,
          certify (DPair.fst (r285SweepLast run)) (pendingHit (DPair.snd (r285SweepLast run)))
            (length (r285SweepSites run)) attempt veto readback
            (r289ReadPhysicalTerminal (DPair.fst (r285SweepLast run)) role (DPair.snd (r285SweepLast run)) block
              (length (r285SweepSites run)) attempt observed veto))))))
  where
    0 certify :
      (prior : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
      (left : LocatedActionOccurrence (transitionAction leftCell) (cursorTrace prior)) ->
      (spent : Nat) -> (seen : R285PhysicalAttempt prior left block) ->
      R286VetoAtOffset {prior} {left} {rightBlock = block} spent seen ->
      R288TerminalReadback prior role left block seen -> R289TerminalRefusal prior role left block seen ->
      (R289TerminalRefusal prior role left block seen, R289FirstOrchestration prior left block spent seen)
    certify prior left spent seen stop readback refused =
      (refused, r289ClassifyCertifiedTerminal prior role left block spent seen stop refused readback)

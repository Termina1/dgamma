module DGamma.R289FullWidthFromRoster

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
import DGamma.R288RightGuardFromRoster
import DGamma.R289FirstOrchestration
import DGamma.R289FullWidthOrFirstOrchestration
import DGamma.R289TerminalRefusal

%default total
%unbound_implicits off

||| A roster of owned paper activations on the original strict body
||| rules out the actual terminal orchestration. The original run thus
||| spends precisely the full width, with the same serial paper prefix.
public export
0 r289FullWidthFromRoster :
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
  (0 roster : {a, b : SystemState name key value world error} -> (edge : Transition a b) ->
    OccursIn edge (blockBody block) -> (PaperActivationStep edge, transitionActor edge = rightOwner)) ->
  (map (\site => Builtin.snd (Builtin.snd site)) (r285SweepSites run) =
     iterateN (length (r285SweepSites run)) S (transitionCount (traceBeforeBlock block)),
   All (R288OriginalPaperAt block)
     (iterateN (length (r285SweepSites run)) S (transitionCount (traceBeforeBlock block))),
   length (r285SweepSites run) = actorBlockTransitionCount block)
r289FullWidthFromRoster {name} {key} {world} {error} {value} {protocol} {nameEq} {keyEq} {leftOwner} {source} {leftCell}
    bundle unique role block contact run control row authentic roster =
  case r289FullWidthOrFirstOrchestration bundle unique role block contact run control row authentic of
    (serial, paper, Left complete) => (serial, paper, complete)
    (_, _, Right (_ ** (_, (attempt ** (_, _, (_, firstRole)))))) =>
      void (noOrchestration (DPair.fst (r285SweepLast run)) (pendingHit (DPair.snd (r285SweepLast run)))
        (length (r285SweepSites run)) attempt firstRole)
  where
    0 noOrchestration :
      (prior : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
      (left : LocatedActionOccurrence (transitionAction leftCell) (cursorTrace prior)) ->
      (spent : Nat) -> (seen : R285PhysicalAttempt prior left block) ->
      R289FirstOrchestration prior left block spent seen -> Void
    noOrchestration _ _ _ (Left _) no = no
    noOrchestration _ _ _ (Right (_ ** _ ** (_, Left _))) no = no
    noOrchestration _ _ _ (Right (_ ** _ ** (_, Right (_ ** (_, _, Right _))))) no = no
    noOrchestration _ _ _ (Right (_ ** _ ** (_, Right (_ ** (_, _, Left (Left _)))))) no = no
    noOrchestration prior _ _ (Right (_ ** right ** (_, Right (offset ** (bound, at, Left (Right _))))))
        (_, _, _, notPaper) =
      case r288RightGuardFromRoster {leftOwner} bundle prior block roster right offset bound at of
        ((paper, _) ** _) => notPaper paper

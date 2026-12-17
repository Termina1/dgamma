module DGamma.R288IdentityControlInner

import Data.Maybe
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
import DGamma.R285ReplayPhysicalOA
import DGamma.R285Sweep
import DGamma.R285SweepLast
import DGamma.R286InitialPending
import DGamma.R287ControlAtOpeningContact
import DGamma.R287IdentitySweepRow
import DGamma.R287RoleControlAt
import DGamma.R288GuardedInnerSeal

%default total
%unbound_implicits off

||| On the original identity sweep, derive the terminal left lookup from
||| its authentic source row, and foreignness from its original opening
||| contact. No reached-left test or distinct name is supplied by caller.
public export
0 r288IdentityControlInner :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner, controlled : name} ->
  {first, sourceLast, l0, l1 : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {leftCell : Transition l0 l1} ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (0 unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (role : R279BodyOrchestrationAt leftBlock leftCell) ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source) -> {fuel : Nat} ->
  S (locatedActionOrdinal (r285OriginalRoleHit role)) = transitionCount (traceBeforeBlock block) ->
  (run : R285Sweep role block fuel
    (o19InitialCursor nameEq keyEq protocol source bundle unique) (r286InitialPending bundle unique role)) ->
  {action : Action name key value world error} -> {expected : Parent name} -> (control : O19LocalControl controlled action) ->
  (row : R264ControlRow nameEq keyEq expected controlled control leftCell) ->
  R287RoleControlAt (orchestrationOrigin role) expected control row ->
  {request : Action name key value world error} ->
  (right : LocatedActionOccurrence request (cursorTrace (DPair.fst (r285SweepLast run)))) ->
  locatedActionOrdinal right = S (locatedActionOrdinal (pendingHit (DPair.snd (r285SweepLast run)))) ->
  (positive : (PaperActivationStep (locatedTransition right), transitionActor (locatedTransition right) = rightOwner) **
    r281InspectReachedActivation nameEq rightOwner (locatedTransition right) = Right positive) ->
  (seal : R284CertifiedOA (DPair.fst (r285SweepLast run)) (pendingHit (DPair.snd (r285SweepLast run))) right rightOwner **
    r285ReplayPhysicalOA (DPair.fst (r285SweepLast run)) role rightOwner (pendingHit (DPair.snd (r285SweepLast run))) right = Right seal)
r288IdentityControlInner {nameEq} {keyEq} {source} {leftCell} {controlled} {rightOwner} bundle unique role block contact run control row authentic right adjacent positive =
  case r287IdentitySweepRow bundle unique role run control row authentic of
    (found, _) => r288GuardedInnerSeal (DPair.fst (r285SweepLast run)) role (pendingHit (DPair.snd (r285SweepLast run)))
      right adjacent authentic found foreign positive
  where
    0 original : LocatedActionOccurrence (transitionAction leftCell) source
    original = r285OriginalRoleHit role

    0 foreign : Not (controlled = rightOwner)
    foreign = r287ControlAtOpeningContact nameEq keyEq (replayAligned bundle) control
      (MkLocatedActionOccurrence _ _ (beforeActionOccurrence original) (locatedTransition original) (afterActionOccurrence original)
        (trans (locatedAction original) (controlRequest row)) (actionOccurrenceDecomposition original)) block contact

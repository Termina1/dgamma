module DGamma.R288GuardedInnerSeal

import Data.Maybe
import Decidable.Decidable
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R259ActivationKind
import DGamma.R259ReadActivation
import DGamma.R264ControlRow
import DGamma.R264RegistrationRow
import DGamma.R279BodyOrchestrationAt
import DGamma.R281InspectReachedActivation
import DGamma.R281InspectReachedLeft
import DGamma.R281ReachedLeftRefusal
import DGamma.R281ReachedOARefusal
import DGamma.R281ReachedOASuccess
import DGamma.R282HopHistory
import DGamma.R284CertifiedOA
import DGamma.R285ReplayPhysicalOA
import DGamma.R287InspectAuthenticControl
import DGamma.R287NativePositiveOA
import DGamma.R287RoleControlAt
import DGamma.R288AdjacentContactGuard

%default total
%unbound_implicits off

||| On the exact adjacent pair, read contact and the authentic left
||| control; its original foreign name is still foreign to an owned
||| right activation. C05 then identifies the actual inner seal.
public export
0 r288GuardedInnerSeal :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner, controlled : name} ->
  {first, sourceLast, l0, l1 : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {leftCell : Transition l0 l1} ->
  (prior : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
  (role : R279BodyOrchestrationAt leftBlock leftCell) ->
  (left : LocatedActionOccurrence (transitionAction leftCell) (cursorTrace prior)) ->
  {request : Action name key value world error} -> (right : LocatedActionOccurrence request (cursorTrace prior)) ->
  locatedActionOrdinal right = S (locatedActionOrdinal left) ->
  {action : Action name key value world error} -> {expected : Parent name} -> {control : O19LocalControl controlled action} ->
  {row : R264ControlRow nameEq keyEq expected controlled control leftCell} ->
  R287RoleControlAt (orchestrationOrigin role) expected control row ->
  lookupFiber {name} {key} {value} {world} {error} @{nameEq} controlled (registry (actionBeforeState left)) = Just (controlFiber row) ->
  Not (controlled = rightOwner) ->
  (positive : (PaperActivationStep (locatedTransition right), transitionActor (locatedTransition right) = rightOwner) **
    r281InspectReachedActivation nameEq rightOwner (locatedTransition right) = Right positive) ->
  (seal : R284CertifiedOA prior left right rightOwner ** r285ReplayPhysicalOA prior role rightOwner left right = Right seal)
r288GuardedInnerSeal {nameEq} {keyEq} {rightOwner} {controlled} prior role left right adjacent
    {action} {expected} {control} authentic found foreign (activation ** actualRight) =
  case r288AdjacentContactGuard left right adjacent of
    (contact ** actualContact) =>
      case r287InspectAuthenticControl role authentic (replayAligned (cursorBundle prior)) left found of
        (accepted ** actualLeft) =>
          r287NativePositiveOA prior role rightOwner left right contact activation
            (controlled ** action ** control ** expected ** accepted) actualContact actualRight actualLeft
            (\same => foreign (trans same (Builtin.snd activation)))

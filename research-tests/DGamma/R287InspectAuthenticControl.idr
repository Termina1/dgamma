module DGamma.R287InspectAuthenticControl

import Data.List.Elem
import Data.Maybe
import Decidable.Decidable
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R247ControlPhase
import DGamma.R247LocatedCheckedEquation
import DGamma.R247ReadControlPhase
import DGamma.R264ControlRow
import DGamma.R264ReadRegistrationHead
import DGamma.R264RegistrationRow
import DGamma.R265ChildParent
import DGamma.R265ControlPresent
import DGamma.R279BodyOrchestrationAt
import DGamma.R279CoreOrchestrationCell
import DGamma.R279BundleOrchestrationCell
import DGamma.R281InspectReachedLeft
import DGamma.R281ReadReachedControl
import DGamma.R281ReachedLeftRefusal
import DGamma.R287RoleControlAt
import DGamma.R287ReadExpectedControl

%default total
%unbound_implicits off

||| Read the unchanged reached-left inspector on a genuine original
||| control. At its actual reached lookup it returns the original
||| controlled name, request and expected parent (not an alias profile).
public export
0 r287InspectAuthenticControl :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, controlled : name} ->
  {first, sourceLast, reachedLast, l0, l1 : SystemState name key value world error} ->
  {source : Transitions first sourceLast} -> {reached : Transitions first reachedLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {leftCell : Transition l0 l1} -> (role : R279BodyOrchestrationAt leftBlock leftCell) ->
  {action : Action name key value world error} -> {expected : Parent name} -> {control : O19LocalControl controlled action} ->
  {row : R264ControlRow nameEq keyEq expected controlled control leftCell} ->
  R287RoleControlAt (orchestrationOrigin role) expected control row ->
  (aligned : AlignedTransitions name key world error value nameEq keyEq reached) ->
  (hit : LocatedActionOccurrence (transitionAction leftCell) reached) ->
  lookupFiber {name} {key} {value} {world} {error} @{nameEq} controlled (registry (actionBeforeState hit)) = Just (controlFiber row) ->
  (accepted : R264ControlRow nameEq keyEq expected controlled control (locatedTransition hit) **
    r281InspectReachedLeft nameEq keyEq role aligned hit = Right (controlled ** action ** control ** expected ** accepted))
r287InspectAuthenticControl {name} {key} {world} {error} {value} {nameEq} {keyEq} {leftOwner} {controlled} {reached}
    (MkR279BodyOrchestrationAt _ _ _ _ _ _ _)
    (R287CoreControlAt kind member sourceRow) aligned hit found =
  case r287ReadExpectedControl nameEq keyEq aligned controlled (ChildOf leftOwner) kind
      (MkLocatedActionOccurrence _ _ (beforeActionOccurrence hit) (locatedTransition hit) (afterActionOccurrence hit)
        (trans (locatedAction hit) (controlRequest sourceRow)) (actionOccurrenceDecomposition hit))
      (controlFiber sourceRow) found (controlParent sourceRow) of
    (accepted ** exact) => (accepted ** rewrite exact in Refl)
r287InspectAuthenticControl {name} {key} {world} {error} {value} {nameEq} {keyEq} {leftOwner} {controlled} {reached}
    (MkR279BodyOrchestrationAt _ _ _ _ _ _ _)
    (R287AttachedControlAt kind member prior earlier sourceRow) aligned hit found =
  case r287ReadExpectedControl nameEq keyEq aligned controlled Root kind
      (MkLocatedActionOccurrence _ _ (beforeActionOccurrence hit) (locatedTransition hit) (afterActionOccurrence hit)
        (trans (locatedAction hit) (controlRequest sourceRow)) (actionOccurrenceDecomposition hit))
      (controlFiber sourceRow) found (controlParent sourceRow) of
    (accepted ** exact) => (accepted ** rewrite exact in Refl)

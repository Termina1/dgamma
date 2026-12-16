module DGamma.R287NativeLeftRefusalReadback

import Data.List
import Data.Maybe
import Decidable.Decidable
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
import DGamma.R247ControlPhase
import DGamma.R247LocatedCheckedEquation
import DGamma.R247ReadControlPhase
import DGamma.R259ActivationKind
import DGamma.R259ReadActivation
import DGamma.R264ControlRow
import DGamma.R264RegistrationRow
import DGamma.R265ChildParent
import DGamma.R265ControlPresent
import DGamma.R279BodyOrchestrationAt
import DGamma.R281InspectReachedActivation
import DGamma.R281InspectReachedLeft
import DGamma.R281MeasureReachedContact
import DGamma.R281ReadReachedControl
import DGamma.R281ReachedLeftRefusal
import DGamma.R281ReachedOARefusal
import DGamma.R281ReachedOASuccess
import DGamma.R282HopHistory
import DGamma.R284CertifiedOA
import DGamma.R285ReplayPhysicalOA

%default total
%unbound_implicits off

||| Read back the left-refusal constructor of the native guard core
||| from its own three component observations, without a new dispatch.
public export
0 r287NativeLeftRefusalReadback :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner : name} ->
  {first, sourceLast, l0, l1 : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {leftCell : Transition l0 l1} ->
  (prior : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
  (role : R279BodyOrchestrationAt leftBlock leftCell) -> (rightOwner : name) ->
  (left : LocatedActionOccurrence (transitionAction leftCell) (cursorTrace prior)) ->
  {rightRequest : Action name key value world error} -> (right : LocatedActionOccurrence rightRequest (cursorTrace prior)) ->
  (contact : (joint : actionAfterState left = actionBeforeState right **
    (S (locatedActionOrdinal left) = locatedActionOrdinal right,
     appendTransitions (beforeActionOccurrence left) (MoreTransitions (locatedTransition left)
       (MoreTransitions (replace {p = \at => Transition at (actionAfterState right)} (sym joint) (locatedTransition right))
         (afterActionOccurrence right))) = cursorTrace prior))) ->
  (activation : (PaperActivationStep (locatedTransition right), transitionActor (locatedTransition right) = rightOwner)) ->
  (refusal : R281ReachedLeftRefusal nameEq keyEq (locatedTransition left)) ->
  (0 actualContact : r281MeasureReachedContact left right = Right contact) ->
  (0 actualActivation : r281InspectReachedActivation nameEq rightOwner (locatedTransition right) = Right activation) ->
  (0 actualRefusal : r281InspectReachedLeft nameEq keyEq role (replayAligned (cursorBundle prior)) left = Left refusal) ->
  r285ReplayPhysicalOA prior role rightOwner left right = Left (Right (Right (Left refusal)))
r287NativeLeftRefusalReadback prior role rightOwner left right (joint ** (width, frame)) (paper, owns) refusal
    actualContact actualActivation actualRefusal =
  rewrite actualContact in rewrite actualActivation in rewrite actualRefusal in Refl

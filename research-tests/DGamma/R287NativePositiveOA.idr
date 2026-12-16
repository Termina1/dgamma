module DGamma.R287NativePositiveOA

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
import DGamma.CP5O19ExpandedControlActivationSpike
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
import DGamma.R284CertifySealedOA
import DGamma.R285ReplayPhysicalOA

%default total
%unbound_implicits off

||| Read the success of the original native dispatcher from its actual
||| contact and guard observations. The certificate is the existing
||| guard core's seal, not a second or externally supplied swap.
public export
0 r287NativePositiveOA :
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
  (acceptance : (controlled : name ** action : Action name key value world error ** control : O19LocalControl controlled action **
    expected : Parent name ** R264ControlRow nameEq keyEq expected controlled control (locatedTransition left))) ->
  (0 actualContact : r281MeasureReachedContact left right = Right contact) ->
  (0 actualActivation : r281InspectReachedActivation nameEq rightOwner (locatedTransition right) = Right activation) ->
  (0 actualLeft : r281InspectReachedLeft nameEq keyEq role (replayAligned (cursorBundle prior)) left = Right acceptance) ->
  Not (DPair.fst acceptance = transitionActor (locatedTransition right)) ->
  (seal : R284CertifiedOA prior left right rightOwner ** r285ReplayPhysicalOA prior role rightOwner left right = Right seal)
r287NativePositiveOA {name} {key} {world} {error} {value} {protocol} {nameEq} {keyEq}
    prior role rightOwner left right@(MkLocatedActionOccurrence _ afterState _ edge later _ _)
    (Refl ** (width, frame)) (paper, owns) (controlled ** action ** control ** expected ** row)
    actualContact actualActivation actualLeft apart = decide (decEq @{nameEq} controlled (transitionActor edge)) Refl
  where
    0 replay : (apartHere : Not (controlled = transitionActor edge)) ->
      (fiber : Fiber name key value world error **
        (diamond : LocalRelationalDiamond name key world error value nameEq keyEq (locatedTransition left) edge **
          (AdjacentSwapResult name key world error value protocol nameEq keyEq (cursorTrace prior)
            (beforeActionOccurrence left) (locatedTransition left) edge later diamond,
           lookupFiber {name} {key} {value} {world} {error} @{nameEq} controlled (registry (actionBeforeState left)) = Just fiber,
           lookupFiber {name} {key} {value} {world} {error} @{nameEq} controlled (registry (swappedMiddle diamond)) = Just fiber)))
    replay apartHere = o19ControlActivationReplay nameEq keyEq protocol (cursorTrace prior) (beforeActionOccurrence left)
      (locatedTransition left) edge later frame (cursorBundle prior) control (controlRequest row) paper apartHere

    0 decide : (seen : Dec (controlled = transitionActor edge)) ->
      (0 exact : decEq @{nameEq} controlled (transitionActor edge) = seen) ->
      (seal : R284CertifiedOA prior left right rightOwner ** r285ReplayPhysicalOA prior role rightOwner left right = Right seal)
    decide (Yes alias) _ = void (apart alias)
    decide (No foreign) decided = finish (replay foreign) Refl
      where
        0 finish : (seen : (fiber : Fiber name key value world error **
            (diamond : LocalRelationalDiamond name key world error value nameEq keyEq (locatedTransition left) edge **
              (AdjacentSwapResult name key world error value protocol nameEq keyEq (cursorTrace prior)
                (beforeActionOccurrence left) (locatedTransition left) edge later diamond,
               lookupFiber {name} {key} {value} {world} {error} @{nameEq} controlled (registry (actionBeforeState left)) = Just fiber,
               lookupFiber {name} {key} {value} {world} {error} @{nameEq} controlled (registry (swappedMiddle diamond)) = Just fiber)))) ->
          (0 exact : replay foreign = seen) ->
          (seal : R284CertifiedOA prior left right rightOwner ** r285ReplayPhysicalOA prior role rightOwner left right = Right seal)
        finish (fiber ** (diamond ** (node, found, movedFound))) observed =
          (r284CertifySealedOA prior left right Refl width frame controlled action control expected row paper owns foreign
            fiber diamond node found movedFound **
            rewrite actualContact in rewrite actualActivation in rewrite actualLeft in rewrite decided in rewrite observed in Refl)

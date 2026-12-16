module DGamma.R282SuccessNeedsForeignActor

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19AdjacentReplayProducerSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R264ControlRow
import DGamma.R281ReachedOASuccess

%default total
%unbound_implicits off

||| Necessity of the causal guard on an actual crossing. The left operand
||| is the name controlled by the reached Retire/Remove, NOT its block
||| owner. The right operand is the actor of the actual reached activation.
public export
0 r282SuccessNeedsForeignActor :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {rightOwner : name} ->
  {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {prior : O19ReachedCursor name key world error value protocol nameEq keyEq source} ->
  {leftRequest, rightRequest : Action name key value world error} ->
  {left : LocatedActionOccurrence leftRequest (cursorTrace prior)} ->
  {right : LocatedActionOccurrence rightRequest (cursorTrace prior)} ->
  (step : R281ReachedOASuccess prior left right rightOwner) ->
  (actionOwner leftRequest = reachedControlled step,
   transitionActor (locatedTransition right) = actionOwner rightRequest,
   Not (actionOwner leftRequest = actionOwner rightRequest),
   Not (actionOwner leftRequest = rightOwner))
r282SuccessNeedsForeignActor {left} {right} step =
  (controlName, actorName,
   \alias => reachedDistinct step (trans (sym controlName) (trans alias (sym actorName))),
   \alias => reachedDistinct step (trans (sym controlName) (trans alias (sym (reachedActivationOwned step)))))
  where
    0 controlName : actionOwner leftRequest = reachedControlled step
    controlName = trans (cong actionOwner (trans (sym (locatedAction left)) (controlRequest (reachedRow step))))
      (o19ControlOwner (reachedControl step))

    0 actorName : transitionActor (locatedTransition right) = actionOwner rightRequest
    actorName = trans (o19TransitionActorOwner (locatedTransition right)) (cong actionOwner (locatedAction right))

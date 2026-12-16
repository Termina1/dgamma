module DGamma.CP5L3R50StampedAnchorAgreement

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48IteratorStageAtYield
import DGamma.CP5L3R48LocatedYield
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R48StageYield
import DGamma.CP5L3R48StampedYield
import DGamma.CP5L3R49NativeOriginObservations
import DGamma.CP5L3R50AnchorOutcome
import DGamma.CP5L3R50ForeignPath
import DGamma.CP5L3R50PathOutcomeAgreement
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Specialize finite path agreement to the descriptor of this stamped
||| original. The R49 readback names the actual source yield. This does not
||| construct a move, extract an anchor's closure, or change the actor.
public export
0 l3r50StampedAnchorAgreement :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, finalState : SystemState name key value world error} -> {tape : Transitions first finalState} ->
  {component : Component key value world error} -> {view : View name (dependencies (componentDependencies component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  {stamp : RegistrationGeneration name} ->
  (yielded : L3R48StampedYield nameEq keyEq actor tape component view step rest stamp) ->
  L3R49NativeOriginObservations yielded ->
  TraceIndependent name key world error value keyEq tape ->
  (anchor : EffectState name key value world) ->
  L3R50ForeignPath tape actor
    (projectEffectState @{nameEq} (actionBeforeState (atYieldOccurrence (stampedYield yielded)))) anchor ->
  IteratorOutcomeAgreement name key value world error keyEq
    (iteratorStageOutcomeComponentData nameEq keyEq actor component view step rest anchor)
    (l3r50AnchorOutcome nameEq keyEq (componentProvisions component) actor rest
      (projectEffectState @{nameEq} (actionBeforeState (atYieldOccurrence (stampedYield yielded))))
      (Just (Right (stageAfter (nativeEvaluation (atYieldNative (stampedYield yielded))),
        stageInverse (nativeEvaluation (atYieldNative (stampedYield yielded)))))))
l3r50StampedAnchorAgreement {name} {key} {world} {error} {value} {nameEq} {keyEq} {actor} {component} {view} {step} {rest}
    yielded observations independence anchor path =
  replace {p = \seen => IteratorOutcomeAgreement name key value world error keyEq
      (iteratorStageOutcomeComponentData nameEq keyEq actor component view step rest anchor) seen}
    (projectedEvaluatorRead observations)
    (l3r50PathOutcomeAgreement keyEq (l3r48IteratorStageAtYield (stampedYield yielded)) independence
      (projectEffectState @{nameEq} (actionBeforeState (atYieldOccurrence (stampedYield yielded)))) anchor path)

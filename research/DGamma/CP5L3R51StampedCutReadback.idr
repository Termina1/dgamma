module DGamma.CP5L3R51StampedCutReadback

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
import DGamma.CP5L3R51OutcomeSymmetric
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Present a comparison ending at the physical origin as one from the
||| earlier cut to the literal success (with the original captured inverse).
public export
0 l3r51StampedCutReadback :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, last, source : SystemState name key value world error} -> {trace : Transitions first last} ->
  {component : Component key value world error} -> {view : View name (dependencies (componentDependencies component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  {stamp : RegistrationGeneration name} ->
  (yielded : L3R48StampedYield nameEq keyEq actor trace component view step rest stamp) ->
  L3R49NativeOriginObservations yielded ->
  IteratorOutcomeAgreement name key value world error keyEq
    (iteratorStageOutcome (l3r48IteratorStageAtYield (stampedYield yielded))
      (projectEffectState @{nameEq} (actionBeforeState (atYieldOccurrence (stampedYield yielded)))))
    (iteratorStageOutcome (l3r48IteratorStageAtYield (stampedYield yielded)) (projectEffectState @{nameEq} source)) ->
  IteratorOutcomeAgreement name key value world error keyEq
    (iteratorStageOutcomeComponentData nameEq keyEq actor component view step rest (projectEffectState @{nameEq} source))
    (l3r50AnchorOutcome nameEq keyEq (componentProvisions component) actor rest
      (projectEffectState @{nameEq} (actionBeforeState (atYieldOccurrence (stampedYield yielded))))
      (Just (Right (stageAfter (nativeEvaluation (atYieldNative (stampedYield yielded))),
        stageInverse (nativeEvaluation (atYieldNative (stampedYield yielded)))))))
l3r51StampedCutReadback {name} {key} {world} {error} {value} {nameEq} {keyEq} {actor} {source} {component} {view} {step} {rest}
    yielded observations comparison =
  replace {p = \seen => IteratorOutcomeAgreement name key value world error keyEq
      (iteratorStageOutcomeComponentData nameEq keyEq actor component view step rest (projectEffectState @{nameEq} source)) seen}
    (projectedEvaluatorRead observations) (l3r51OutcomeSymmetric comparison)

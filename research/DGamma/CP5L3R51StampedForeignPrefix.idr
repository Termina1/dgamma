module DGamma.CP5L3R51StampedForeignPrefix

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
import DGamma.CP5L3R51FoldMeasuredPrefix
import DGamma.CP5L3R51ForeignEdgeRead
import DGamma.CP5L3R51MeasuredPrefix
import DGamma.CP5L3R51OccursInLocatedPrefix
import DGamma.CP5L3R51StampedCutReadback
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow a contiguous foreign prefix from an actual earlier cut to this
||| stamped iteration. It is not a chain of caller-supplied map equations.
public export
0 l3r51StampedForeignPrefix :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, last, source : SystemState name key value world error} -> {trace : Transitions first last} ->
  {component : Component key value world error} -> {view : View name (dependencies (componentDependencies component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  {stamp : RegistrationGeneration name} -> {width : Nat} ->
  (yielded : L3R48StampedYield nameEq keyEq actor trace component view step rest stamp) ->
  L3R49NativeOriginObservations yielded -> TraceIndependent name key world error value keyEq trace ->
  (prior : Transitions first source) ->
  (span : Transitions source (actionBeforeState (atYieldOccurrence (stampedYield yielded)))) ->
  (0 split : appendTransitions prior span = beforeActionOccurrence (atYieldOccurrence (stampedYield yielded))) ->
  L3R51MeasuredPrefix (\edge => Not (actor = actionOwner (transitionAction edge))) span width ->
  IteratorOutcomeAgreement name key value world error keyEq
    (iteratorStageOutcomeComponentData nameEq keyEq actor component view step rest (projectEffectState @{nameEq} source))
    (l3r50AnchorOutcome nameEq keyEq (componentProvisions component) actor rest
      (projectEffectState @{nameEq} (actionBeforeState (atYieldOccurrence (stampedYield yielded))))
      (Just (Right (stageAfter (nativeEvaluation (atYieldNative (stampedYield yielded))),
        stageInverse (nativeEvaluation (atYieldNative (stampedYield yielded)))))))
l3r51StampedForeignPrefix {nameEq} {keyEq} yielded observations independent prior span split foreignPrefix =
  l3r51StampedCutReadback yielded observations
    (l3r51FoldMeasuredPrefix nameEq keyEq (l3r48IteratorStageAtYield (stampedYield yielded)) foreignPrefix
      (l3r51OccursInLocatedPrefix (atYieldOccurrence (stampedYield yielded)) prior span split)
      (\edge, occurs, distinct => l3r51ForeignEdgeRead nameEq keyEq
        (l3r48IteratorStageAtYield (stampedYield yielded)) independent edge occurs distinct))

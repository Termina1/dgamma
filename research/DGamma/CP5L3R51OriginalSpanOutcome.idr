module DGamma.CP5L3R51OriginalSpanOutcome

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
import DGamma.CP5L3R51OccursInLocatedPrefix
import DGamma.CP5L3R51OriginalSpan
import DGamma.CP5L3R51RetainedFrameRead
import DGamma.CP5L3R51StampedCutReadback
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Read this stamped descriptor at the interval's literal previous own cut.
||| The retaining frame classifier handles an own retirement separately.
public export
0 l3r51OriginalSpanOutcome :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, last : SystemState name key value world error} -> {trace : Transitions first last} ->
  {component : Component key value world error} -> {view : View name (dependencies (componentDependencies component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  {stamp : RegistrationGeneration name} -> {offset : Nat} ->
  (yielded : L3R48StampedYield nameEq keyEq actor trace component view step rest stamp) ->
  L3R49NativeOriginObservations yielded -> TraceIndependent name key world error value keyEq trace ->
  (opening : LastOpeningResult name key world error value nameEq keyEq actor trace) ->
  (physical : L3R51OriginalSpan component view opening (beforeActionOccurrence (atYieldOccurrence (stampedYield yielded))) offset) ->
  IteratorOutcomeAgreement name key value world error keyEq
    (iteratorStageOutcomeComponentData nameEq keyEq actor component view step rest (projectEffectState @{nameEq} (originalAnchor physical)))
    (l3r50AnchorOutcome nameEq keyEq (componentProvisions component) actor rest
      (projectEffectState @{nameEq} (actionBeforeState (atYieldOccurrence (stampedYield yielded))))
      (Just (Right (stageAfter (nativeEvaluation (atYieldNative (stampedYield yielded))),
        stageInverse (nativeEvaluation (atYieldNative (stampedYield yielded)))))))
l3r51OriginalSpanOutcome {nameEq} {keyEq} yielded observations independent opening physical =
  l3r51StampedCutReadback yielded observations
    (l3r51FoldMeasuredPrefix nameEq keyEq (l3r48IteratorStageAtYield (stampedYield yielded)) (classifiedIntervening physical)
      (l3r51OccursInLocatedPrefix (atYieldOccurrence (stampedYield yielded))
        (appendTransitions (traceBeforeLastOpening opening) (MoreTransitions (beginTransition (lastOpeningStep opening)) (fromActualOpening physical)))
        (interveningTape physical) (originalPrefixSplit physical))
      (l3r51RetainedFrameRead nameEq keyEq (l3r48IteratorStageAtYield (stampedYield yielded)) independent))

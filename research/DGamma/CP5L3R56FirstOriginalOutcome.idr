module DGamma.CP5L3R56FirstOriginalOutcome

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48LocatedYield
import DGamma.CP5L3R48OpeningGeneration
import DGamma.CP5L3R48OriginalUndo
import DGamma.CP5L3R48OriginalYieldAtOffset
import DGamma.CP5L3R48ProgramOffset
import DGamma.CP5L3R48StampedYield
import DGamma.CP5L3R48IteratorOutcomeAtOrigin
import DGamma.CP5L3R48IteratorStageAtYield
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R48StageYield
import DGamma.CP5L3R50AnchorOutcome
import DGamma.CP5L3R51OutcomeSymmetric
import DGamma.CP5L3R56FirstOriginalPath
import DGamma.CP5L3R56PathOutcomeAgreement
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| The literal first-stage evaluator at the common start agrees with
||| the captured native inverse and continuation at the real yield. The
||| agreement intentionally does not identify their forward poststates.
public export
0 l3r56FirstOriginalOutcome :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {initial, finalState : SystemState name key value world error} -> {tape : Transitions initial finalState} ->
  {component : Component key value world error} -> {parent : Parent name} -> {bit : Bool} ->
  {table : OwnedTable key value (componentProvisions component)} ->
  {undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {view : View name (dependencies (componentDependencies component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  (body : L3R48OriginalUndo nameEq keyEq actor tape component parent bit table undo view) ->
  (position : L3R48ProgramOffset (componentProgram component) Z step rest) ->
  (0 empty : bindings (registry initial) = []) ->
  AlignedTransitions name key world error value nameEq keyEq tape ->
  TraceIndependent name key world error value keyEq tape ->
  IteratorOutcomeAgreement name key value world error keyEq
    (iteratorStageOutcomeComponentData nameEq keyEq actor component view step rest (projectEffectState @{nameEq} initial))
    (l3r50AnchorOutcome nameEq keyEq (componentProvisions component) actor rest
      (projectEffectState @{nameEq} (actionBeforeState (atYieldOccurrence (stampedYield (l3r48OriginalYieldAtOffset body position)))))
      (Just (Right (stageAfter (nativeEvaluation (atYieldNative (stampedYield (l3r48OriginalYieldAtOffset body position)))),
        stageInverse (nativeEvaluation (atYieldNative (stampedYield (l3r48OriginalYieldAtOffset body position))))))))
l3r56FirstOriginalOutcome {name} {key} {world} {error} {value} {nameEq} {keyEq} {actor} {component} {view} {step} {rest} {initial}
    body position empty aligned independent = l3r51OutcomeSymmetric
  (replace {p = \seen => IteratorOutcomeAgreement name key value world error keyEq seen
    (iteratorStageOutcomeComponentData nameEq keyEq actor component view step rest (projectEffectState @{nameEq} initial))}
    (l3r48IteratorOutcomeAtOrigin (stampedYield (l3r48OriginalYieldAtOffset body position)))
    (l3r56PathOutcomeAgreement keyEq (l3r48IteratorStageAtYield (stampedYield (l3r48OriginalYieldAtOffset body position)))
      independent (l3r56FirstOriginalPath body position empty aligned independent)))

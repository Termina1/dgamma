module DGamma.CP5L3R58IsolatedOutcome

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48IteratorOutcomeAtOrigin
import DGamma.CP5L3R48IteratorStageAtYield
import DGamma.CP5L3R48LocatedYield
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R48StageYield
import DGamma.CP5L3R50AnchorOutcome
import DGamma.CP5L3R51OutcomeSymmetric
import DGamma.CP5L3R56ForeignPath
import DGamma.CP5L3R56PathOutcomeAgreement
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Read inverse and continuation stability on the actual pre-yield
||| path. The path result does not compare the two forward poststates.
public export
0 l3r58IsolatedOutcome :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, last : SystemState name key value world error} -> {tape : Transitions first last} ->
  {component : Component key value world error} -> {view : View name (dependencies (componentDependencies component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  (yielded : L3R48LocatedYield nameEq keyEq actor tape component view step rest) ->
  TraceIndependent name key world error value keyEq tape ->
  (isolated : EffectState name key value world) ->
  L3R56ForeignPath keyEq actor tape isolated (projectEffectState @{nameEq} (actionBeforeState (atYieldOccurrence yielded))) ->
  IteratorOutcomeAgreement name key value world error keyEq
    (iteratorStageOutcomeComponentData nameEq keyEq actor component view step rest isolated)
    (l3r50AnchorOutcome nameEq keyEq (componentProvisions component) actor rest
      (projectEffectState @{nameEq} (actionBeforeState (atYieldOccurrence yielded)))
      (Just (Right (stageAfter (nativeEvaluation (atYieldNative yielded)), stageInverse (nativeEvaluation (atYieldNative yielded))))))
l3r58IsolatedOutcome {name} {key} {world} {error} {value} {nameEq} {keyEq} {actor} {component} {view} {step} {rest}
    yielded independent isolated path = l3r51OutcomeSymmetric
  (replace {p = \seen => IteratorOutcomeAgreement name key value world error keyEq seen
    (iteratorStageOutcomeComponentData nameEq keyEq actor component view step rest isolated)}
    (l3r48IteratorOutcomeAtOrigin yielded)
    (l3r56PathOutcomeAgreement keyEq (l3r48IteratorStageAtYield yielded) independent path))

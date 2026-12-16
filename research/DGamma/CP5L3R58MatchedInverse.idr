module DGamma.CP5L3R58MatchedInverse

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48LocatedYield
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R48StageYield
import DGamma.CP5L3R50AnchorLocalInput
import DGamma.CP5L3R50AnchorOutcome
import DGamma.CP5L3R50ProjectAlignedAnchorUndo
import DGamma.CP5L3R56ForeignPath
import DGamma.CP5L3R58EmptyCapabilityAgreement
import DGamma.CP5L3R58IsolatedInput
import DGamma.CP5L3R58IsolatedOutcome
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Separately compare the actual captured inverses on any normalized
||| input. The two physical outcomes are transported in their own frames.
public export
0 l3r58MatchedInverse :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actorL, actorR : name} ->
  {firstL, endL, firstR, endR : SystemState name key value world error} ->
  {tapeL : Transitions firstL endL} -> {tapeR : Transitions firstR endR} ->
  {component : Component key value world error} ->
  {viewL, viewR : View name (dependencies (componentDependencies component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  (yieldL : L3R48LocatedYield nameEq keyEq actorL tapeL component viewL step rest) ->
  (yieldR : L3R48LocatedYield nameEq keyEq actorR tapeR component viewR step rest) ->
  TraceIndependent name key world error value keyEq tapeL -> TraceIndependent name key world error value keyEq tapeR ->
  (left, right : EffectState name key value world) ->
  L3R56ForeignPath keyEq actorL tapeL left (projectEffectState @{nameEq} (actionBeforeState (atYieldOccurrence yieldL))) ->
  L3R56ForeignPath keyEq actorR tapeR right (projectEffectState @{nameEq} (actionBeforeState (atYieldOccurrence yieldR))) ->
  dependencies (componentDependencies component) = [] ->
  effectAmbient left = effectAmbient right ->
  bindings (effectTables left actorL) = bindings (effectTables right actorR) ->
  (input : LocalState key value world (componentProvisions component)) ->
  LocalStateRuntimeRelated
    (stageInverse (nativeEvaluation (atYieldNative yieldL)) (normalizeLocal @{keyEq} (componentProvisions component) input))
    (stageInverse (nativeEvaluation (atYieldNative yieldR)) (normalizeLocal @{keyEq} (componentProvisions component) input))
l3r58MatchedInverse {nameEq} {keyEq} {actorL} {actorR} {component} {viewL} {viewR} {step} {rest}
    yieldL yieldR independentL independentR left right pathL pathR empty ambient rows =
  l3r50ProjectAlignedAnchorUndo nameEq keyEq actorL actorR component viewL viewR step rest left right
    (stageInverse (nativeEvaluation (atYieldNative yieldL))) (stageInverse (nativeEvaluation (atYieldNative yieldR)))
    (l3r58EmptyCapabilityAgreement keyEq viewL viewR left right empty)
    (l3r58IsolatedInput keyEq (componentProvisions component) actorL actorR left right ambient rows)
    (l3r58IsolatedOutcome yieldL independentL left pathL) (l3r58IsolatedOutcome yieldR independentR right pathR)

module DGamma.CP5L3R58PushMatchedInverses

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48LocatedYield
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R48StageYield
import DGamma.CP5L3R56ForeignPath
import DGamma.CP5L3R58MatchedInverse
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Compose exactly the two native spine pushes using the path-based
||| inverse proof, not either forward image or a uniform callback law.
public export
0 l3r58PushMatchedInverses :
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
  AccumulatorRelated (atYieldPriorUndo yieldL) (atYieldPriorUndo yieldR) ->
  AccumulatorRelated
    (pushLocalUndo @{keyEq} (componentProvisions component) (atYieldPriorUndo yieldL) (stageInverse (nativeEvaluation (atYieldNative yieldL))))
    (pushLocalUndo @{keyEq} (componentProvisions component) (atYieldPriorUndo yieldR) (stageInverse (nativeEvaluation (atYieldNative yieldR))))
l3r58PushMatchedInverses {keyEq} {component} yieldL yieldR independentL independentR left right pathL pathR empty ambient rows related =
  pushLocalUndoRuntimeRelated keyEq (componentProvisions component) (atYieldPriorUndo yieldL) (atYieldPriorUndo yieldR)
    (stageInverse (nativeEvaluation (atYieldNative yieldL))) (stageInverse (nativeEvaluation (atYieldNative yieldR))) related
    (l3r58MatchedInverse yieldL yieldR independentL independentR left right pathL pathR empty ambient rows)

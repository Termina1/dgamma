module DGamma.CP5L3R58MatchedForward

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48IteratorStageAtYield
import DGamma.CP5L3R48LocatedYield
import DGamma.CP5L3R56ForeignPath
import DGamma.CP5L3R57ExchangeAtYield
import DGamma.CP5L3R58CompareForwardImages
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Exchange the same literal step and continuation at the two original
||| occurrences. Both returned paths end at their real physical successors.
public export
0 l3r58MatchedForward :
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
  (imageL : EffectState name key value world ** imageR : EffectState name key value world **
    ((runTraceEffectTransformation (TraceGenerator (IteratorForwardGenerator (l3r48IteratorStageAtYield yieldL))) left = Just imageL,
      L3R56ForeignPath keyEq actorL tapeL imageL (projectEffectState @{nameEq} (actionAfterState (atYieldOccurrence yieldL)))),
     (runTraceEffectTransformation (TraceGenerator (IteratorForwardGenerator (l3r48IteratorStageAtYield yieldR))) right = Just imageR,
      L3R56ForeignPath keyEq actorR tapeR imageR (projectEffectState @{nameEq} (actionAfterState (atYieldOccurrence yieldR)))),
     effectAmbient imageL = effectAmbient imageR,
     bindings (effectTables imageL actorL) = bindings (effectTables imageR actorR)))
l3r58MatchedForward yieldL yieldR independentL independentR left right pathL pathR empty ambient rows =
  case l3r57ExchangeAtYield yieldL independentL pathL of
    (imageL ** (ranL, afterL)) => case l3r57ExchangeAtYield yieldR independentR pathR of
      (imageR ** (ranR, afterR)) =>
        case l3r58CompareForwardImages yieldL yieldR left right imageL imageR empty ambient rows ranL ranR of
          (ambientAfter, ownAfter) => (imageL ** imageR ** ((ranL, afterL), (ranR, afterR), ambientAfter, ownAfter))

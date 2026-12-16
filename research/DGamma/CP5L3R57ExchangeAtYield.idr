module DGamma.CP5L3R57ExchangeAtYield

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48IteratorOutcomeAtOrigin
import DGamma.CP5L3R48IteratorStageAtYield
import DGamma.CP5L3R48LocatedYield
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R48StageYield
import DGamma.CP5L3R56ComposePath
import DGamma.CP5L3R56ForeignPath
import DGamma.CP5L3R57ExchangePath
import DGamma.CP5L3R57ForwardFromYield
import DGamma.CP5L3R57NativeYieldFrame
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Exchange at a literal native capture. The last bridge, from the
||| physical evaluator image to the actual post-yield cut, is separate
||| from the algebraic far corners.
public export
0 l3r57ExchangeAtYield :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {initial, finalState : SystemState name key value world error} -> {tape : Transitions initial finalState} ->
  {component : Component key value world error} -> {view : View name (dependencies (componentDependencies component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  (yielded : L3R48LocatedYield nameEq keyEq actor tape component view step rest) ->
  TraceIndependent name key world error value keyEq tape ->
  {isolated : EffectState name key value world} ->
  L3R56ForeignPath keyEq actor tape isolated (projectEffectState @{nameEq} (actionBeforeState (atYieldOccurrence yielded))) ->
  (isolatedAfter : EffectState name key value world **
    (runTraceEffectTransformation (TraceGenerator (IteratorForwardGenerator (l3r48IteratorStageAtYield yielded))) isolated = Just isolatedAfter,
     L3R56ForeignPath keyEq actor tape isolatedAfter (projectEffectState @{nameEq} (actionAfterState (atYieldOccurrence yielded)))))
l3r57ExchangeAtYield {keyEq} yielded independent path =
  case l3r57ExchangePath keyEq (l3r48IteratorStageAtYield yielded) independent path
      (l3r57ForwardFromYield (l3r48IteratorStageAtYield yielded) (l3r48IteratorOutcomeAtOrigin yielded)) of
    (isolatedAfter ** (ran, exchanged)) => (isolatedAfter ** (ran,
      l3r56ComposePath exchanged (L3R56Bridge (l3r57NativeYieldFrame (atYieldNative yielded)) L3R56Stay)))

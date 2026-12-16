module DGamma.CP5L3R57ExchangeSpanYield

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48IteratorStageAtYield
import DGamma.CP5L3R48LocatedYield
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R48StageYield
import DGamma.CP5L3R51OriginalSpan
import DGamma.CP5L3R56ComposePath
import DGamma.CP5L3R56ForeignPath
import DGamma.CP5L3R57ExchangeAtYield
import DGamma.CP5L3R57OriginalSpanPath
import DGamma.CP5L3R57YieldOwnEntries
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| One continuation step at an arbitrary original offset. Its source
||| path must meet the real R51 anchor, not an arbitrary related cut.
public export
0 l3r57ExchangeSpanYield :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, last : SystemState name key value world error} -> {tape : Transitions first last} ->
  {component : Component key value world error} -> {view : View name (dependencies (componentDependencies component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  {offset : Nat} ->
  (opening : LastOpeningResult name key world error value nameEq keyEq actor tape) ->
  (yielded : L3R48LocatedYield nameEq keyEq actor tape component view step rest) ->
  (span : L3R51OriginalSpan component view opening (beforeActionOccurrence (atYieldOccurrence yielded)) offset) ->
  TraceIndependent name key world error value keyEq tape ->
  {isolated : EffectState name key value world} ->
  L3R56ForeignPath keyEq actor tape isolated (projectEffectState @{nameEq} (originalAnchor span)) ->
  (isolatedAfter : EffectState name key value world **
    (runTraceEffectTransformation (TraceGenerator (IteratorForwardGenerator (l3r48IteratorStageAtYield yielded))) isolated = Just isolatedAfter,
     L3R56ForeignPath keyEq actor tape isolatedAfter (projectEffectState @{nameEq} (actionAfterState (atYieldOccurrence yielded))),
     bindings (effectTables isolatedAfter actor) =
       bindings (ownedValues (localTable (stageAfter (nativeEvaluation (atYieldNative yielded)))))))
l3r57ExchangeSpanYield opening yielded span independent path =
  case l3r57ExchangeAtYield yielded independent
      (l3r56ComposePath path (l3r57OriginalSpanPath opening (atYieldOccurrence yielded) span)) of
    (isolatedAfter ** (ran, exchanged)) => (isolatedAfter ** (ran, exchanged,
      l3r57YieldOwnEntries (atYieldNative yielded) exchanged))

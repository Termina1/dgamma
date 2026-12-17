module DGamma.CP5L3R7NoKeyTransformationsTotal

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R7NoKeyForwardTotal
import DGamma.CP5L3R7NoKeyStageYields
import DGamma.Metatheory
import DGamma.Unified
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Construct the output of one whole native generator composition on an
||| arbitrary input. This theorem concerns definedness, not independence or
||| the exact IteratorOutcomeStableUnder consumer.
export
0 l3r7NoKeyTransformationsTotal :
  {first, end : SystemState Nat Void (const Unit) Unit Void} ->
  {tape : Transitions first end} -> {actor : Nat} ->
  (transformation : TraceEffectTransformation Nat Void Unit Void (const Unit) actor tape) ->
  (origin : EffectState Nat Void (const Unit) Unit) ->
  (after : EffectState Nat Void (const Unit) Unit ** runTraceEffectTransformation transformation origin = Just after)
l3r7NoKeyTransformationsTotal {tape} transformation origin = runTotal transformation origin
  where
    State : Type
    State = EffectState Nat Void (const Unit) Unit

    Returns : PartialEffectMap Nat Void (const Unit) Unit -> Type
    Returns f = (state : State) -> (after : State ** f state = Just after)

    0 atStage : {actor : Nat} -> (stage : IteratorStage Nat Void Unit Void (const Unit) actor tape) ->
      (state : State) -> {after : State} -> {inverse : PartialEffectMap Nat Void (const Unit) Unit} ->
      {continuation : IteratorContinuation Void (const Unit) Unit Void} ->
      iteratorStageOutcome stage state = Just (IteratorYielded after inverse continuation) ->
      iteratorStageEffect stage state = Just (after, inverse, continuation)
    atStage (StageFromAdvance _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) state yielded = rewrite yielded in Refl

    0 forwardObservation : {actor : Nat} -> (stage : IteratorStage Nat Void Unit Void (const Unit) actor tape) ->
      (state : State) -> traceGeneratorMap (IteratorForwardGenerator stage) state =
        map (\(after, _, _) => after) (iteratorStageEffect stage state)
    forwardObservation (StageFromAdvance _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) state = Refl

    0 inverseDefined : {actor : Nat} -> (stage : IteratorStage Nat Void Unit Void (const Unit) actor tape) ->
      (origin, state : State) -> {after, restored : State} ->
      {inverse : PartialEffectMap Nat Void (const Unit) Unit} ->
      {continuation : IteratorContinuation Void (const Unit) Unit Void} ->
      iteratorStageOutcome stage origin = Just (IteratorYielded after inverse continuation) ->
      inverse state = Just restored -> traceGeneratorMap (IteratorYieldedGenerator stage origin) state = Just restored
    inverseDefined (StageFromAdvance _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) origin state exact runs =
      rewrite exact in runs

    0 generator : {actor : Nat} -> (gen : TraceEffectGenerator Nat Void Unit Void (const Unit) actor tape) ->
      Returns (traceGeneratorMap gen)
    generator (ActualForwardGenerator before afterState nameEq dict action tag checked occurs matches) origin =
      l3r7NoKeyForwardTotal (Fired {before} {afterState} nameEq dict action tag checked) origin
    generator (IteratorForwardGenerator stage) origin =
      case l3r7NoKeyStageYields stage of
        (continuation ** read) => case read origin of
          (after ** inverse ** (exact, _)) => (after ** trans (forwardObservation stage origin)
            (cong (map (\(next, _, _) => next)) (atStage stage origin exact)))
    generator (IteratorYieldedGenerator stage birth) origin =
      case l3r7NoKeyStageYields stage of
        (continuation ** read) => case read birth of
          (after ** inverse ** (exact, available)) => case available origin of
            (restored ** runs) => (restored ** inverseDefined stage birth origin exact runs)

    0 compose : (after, before : PartialEffectMap Nat Void (const Unit) Unit) ->
      Returns after -> Returns before -> Returns (partialCompose after before)
    compose after before a b state = case b state of
      (middle ** gotMiddle) => case a middle of
        (output ** gotOutput) => (output ** rewrite gotMiddle in gotOutput)

    0 runTotal : {actor : Nat} -> (t : TraceEffectTransformation Nat Void Unit Void (const Unit) actor tape) ->
      Returns (runTraceEffectTransformation t)
    runTotal TraceIdentity origin = (origin ** Refl)
    runTotal (TraceGenerator gen) origin = generator gen origin
    runTotal (TraceCompose after before) origin = compose (runTraceEffectTransformation after)
      (runTraceEffectTransformation before) (runTotal after) (runTotal before) origin

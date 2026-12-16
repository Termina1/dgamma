module DGamma.CP5L3R48IteratorOutcomeAtOrigin

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionFrameCore
import DGamma.CP5L3R48IteratorStageAtYield
import DGamma.CP5L3R48LocatedYield
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R48StageYield
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| The Definition-60 stage evaluator, at this actual origin projection,
||| reads exactly the observed committed capability and normalized actor
||| table, and yields this actual captured inverse and literal continuation.
public export
0 l3r48IteratorOutcomeAtOrigin :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {initial, finalState : SystemState name key value world error} -> {tape : Transitions initial finalState} ->
  {component : Component key value world error} -> {view : View name (dependencies (componentDependencies component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  (yielded : L3R48LocatedYield nameEq keyEq actor tape component view step rest) ->
  iteratorStageOutcome (l3r48IteratorStageAtYield yielded)
    (projectEffectState @{nameEq} (actionBeforeState (atYieldOccurrence yielded))) =
  Just (IteratorYielded
    (setEffectTable @{nameEq} actor (ownedValues (localTable (stageAfter (nativeEvaluation (atYieldNative yielded)))))
      (setEffectAmbient (localWorld (stageAfter (nativeEvaluation (atYieldNative yielded))))
        (projectEffectState @{nameEq} (actionBeforeState (atYieldOccurrence yielded)))))
    (yieldedInverseEffectMap nameEq keyEq actor (componentProvisions component) (stageInverse (nativeEvaluation (atYieldNative yielded))))
    (MkIteratorContinuation rest))
l3r48IteratorOutcomeAtOrigin {name} {key} {world} {error} {value} {nameEq} {keyEq} {actor} {component} {view} {step} {rest} yielded =
  rewrite capabilityExact in rewrite actorTableExact in rewrite stageRan (nativeEvaluation (atYieldNative yielded)) in Refl
  where
    0 capabilityExact : resolveEffectValues {name} {key} {value} {world} @{keyEq}
      (dependencies (componentDependencies component)) view
      (projectEffectState @{nameEq} (actionBeforeState (atYieldOccurrence yielded))) =
      Just (stageCapability (nativeEvaluation (atYieldNative yielded)))
    capabilityExact = trans (resolveEffectValuesProjected nameEq keyEq (dependencies (componentDependencies component)) view
      (actionBeforeState (atYieldOccurrence yielded))) (stageCapabilityRead (nativeEvaluation (atYieldNative yielded)))
    0 actorTableExact : effectTables (projectEffectState @{nameEq} (actionBeforeState (atYieldOccurrence yielded))) actor =
      ownedValues (nativeTable (atYieldNative yielded))
    actorTableExact = projectedActorTable nameEq actor (actionBeforeState (atYieldOccurrence yielded))
      (MkFiber component (nativeParent (atYieldNative yielded)) (nativeBit (atYieldNative yielded))
        (nativeTable (atYieldNative yielded)) (Reloading (step :: rest) (atYieldPriorUndo yielded) view)) (nativeSource (atYieldNative yielded))

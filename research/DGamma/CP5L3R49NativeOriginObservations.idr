module DGamma.CP5L3R49NativeOriginObservations

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48IteratorStageAtYield
import DGamma.CP5L3R48LocatedYield
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R48StageYield
import DGamma.CP5L3R48StampedYield
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| The projected evaluator inputs and outcome at one stamped native cut.
||| The view, resolver, and actor coordinate belong to this original only.
public export
record L3R49NativeOriginObservations
  {name, key, world, error : Type} {value : key -> Type}
  {nameEq : DecEq name} {keyEq : DecEq key} {actor : name}
  {first, finalState : SystemState name key value world error} {tape : Transitions first finalState}
  {component : Component key value world error} {view : View name (dependencies (componentDependencies component))}
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)}
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))}
  {stamp : RegistrationGeneration name}
  (0 yielded : L3R48StampedYield nameEq keyEq actor tape component view step rest stamp) where
  constructor MkL3R49NativeOriginObservations
  0 projectedCapabilityRead : resolveEffectValues {name} {key} {value} {world} @{keyEq}
    (dependencies (componentDependencies component)) view
    (projectEffectState @{nameEq} (actionBeforeState (atYieldOccurrence (stampedYield yielded)))) =
    Just (stageCapability (nativeEvaluation (atYieldNative (stampedYield yielded))))
  0 projectedLocalInput :
    MkLocalState
      (effectAmbient (projectEffectState @{nameEq} (actionBeforeState (atYieldOccurrence (stampedYield yielded)))))
      (restrictOwnedPreservingOrder @{keyEq} (componentProvisions component)
        (effectTables (projectEffectState @{nameEq} (actionBeforeState (atYieldOccurrence (stampedYield yielded)))) actor)) =
    MkLocalState
      (worldState (actionBeforeState (atYieldOccurrence (stampedYield yielded))))
      (restrictOwnedPreservingOrder @{keyEq} (componentProvisions component)
        (ownedValues (nativeTable (atYieldNative (stampedYield yielded)))))
  0 projectedEvaluatorRead : iteratorStageOutcome (l3r48IteratorStageAtYield (stampedYield yielded))
    (projectEffectState @{nameEq} (actionBeforeState (atYieldOccurrence (stampedYield yielded)))) =
    Just (IteratorYielded
      (setEffectTable @{nameEq} actor (ownedValues (localTable (stageAfter (nativeEvaluation (atYieldNative (stampedYield yielded))))))
        (setEffectAmbient (localWorld (stageAfter (nativeEvaluation (atYieldNative (stampedYield yielded)))))
          (projectEffectState @{nameEq} (actionBeforeState (atYieldOccurrence (stampedYield yielded))))))
      (yieldedInverseEffectMap nameEq keyEq actor (componentProvisions component)
        (stageInverse (nativeEvaluation (atYieldNative (stampedYield yielded)))))
      (MkIteratorContinuation rest))

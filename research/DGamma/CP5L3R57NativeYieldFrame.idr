module DGamma.CP5L3R57NativeYieldFrame

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4DeletionFrameCore
import DGamma.CP4DeletionFrames
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R48StageYield
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| The literal local callback output, installed in its capture frame, is
||| related to the actual post-yield cut. A frame is not state equality.
public export
0 l3r57NativeYieldFrame :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {before, afterState : SystemState name key value world error} -> {edge : Transition before afterState} ->
  {component : Component key value world error} -> {view : View name (dependencies (componentDependencies component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  {accum : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  (native : L3R48NativeYield nameEq keyEq actor edge component view step rest accum) ->
  EffectStateRelated keyEq
    (setEffectTable @{nameEq} actor (ownedValues (localTable (stageAfter (nativeEvaluation native))))
      (setEffectAmbient (localWorld (stageAfter (nativeEvaluation native))) (projectEffectState @{nameEq} before)))
    (projectEffectState @{nameEq} afterState)
l3r57NativeYieldFrame {name} {key} {world} {error} {value} {nameEq} {keyEq} {actor}
    {before = MkSystemState ambient source} {afterState} {component} {view} {step} {rest} {accum} native =
  case actualTransitionEffectFrame nameEq keyEq (LAdvance actor) (nativeTag native) (MkSystemState ambient source) afterState (nativeChecked native) of
    MkActualEffectFrame related =>
      case replace {p = \seen => PartialRelated (EffectState name key value world) (EffectStateRelated keyEq)
          seen (Just (projectEffectState @{nameEq} afterState))} nativeRuns related of
        PartialDefined exactFrame => exactFrame
  where
    0 resolved : resolveEffectValues @{keyEq} (dependencies (componentDependencies component)) view
        (projectEffectState @{nameEq} (the (SystemState name key value world error) (MkSystemState ambient source))) =
      Just (stageCapability (nativeEvaluation native))
    resolved = trans (resolveEffectValuesProjected nameEq keyEq (dependencies (componentDependencies component)) view
      (the (SystemState name key value world error) (MkSystemState ambient source))) (stageCapabilityRead (nativeEvaluation native))

    0 nativeRuns : partialEffectMapFor nameEq keyEq (LAdvance actor) (nativeTag native)
        (the (SystemState name key value world error) (MkSystemState ambient source))
        (projectEffectState @{nameEq} (the (SystemState name key value world error) (MkSystemState ambient source))) =
      Just (setEffectTable @{nameEq} actor (ownedValues (localTable (stageAfter (nativeEvaluation native))))
        (setEffectAmbient (localWorld (stageAfter (nativeEvaluation native)))
          (projectEffectState @{nameEq} (the (SystemState name key value world error) (MkSystemState ambient source)))))
    nativeRuns = case nativeDestination native of
      Left (_, tag, _) => rewrite tag in
        partialEffectMapAdvanceFinishRuns nameEq keyEq actor ambient source component (nativeParent native) (nativeBit native)
          (nativeTable native) step rest accum view (stageCapability (nativeEvaluation native)) (nativeSource native) resolved
          (stageAfter (nativeEvaluation native)) (stageInverse (nativeEvaluation native)) (stageRan (nativeEvaluation native))
      Right (_ ** _ ** (_, tag, _)) => rewrite tag in
        partialEffectMapAdvanceIterRuns nameEq keyEq actor ambient source component (nativeParent native) (nativeBit native)
          (nativeTable native) step rest accum view (stageCapability (nativeEvaluation native)) (nativeSource native) resolved
          (stageAfter (nativeEvaluation native)) (stageInverse (nativeEvaluation native)) (stageRan (nativeEvaluation native))

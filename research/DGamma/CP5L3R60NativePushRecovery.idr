module DGamma.CP5L3R60NativePushRecovery

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RecoverySelectedEffect
import DGamma.CP5L3R48IteratorStageAtYield
import DGamma.CP5L3R48LocatedYield
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R48StageYield
import DGamma.CP5L3R50AnchorLocalInput
import DGamma.CP5L3R56ForeignPath
import DGamma.CP5L3R57LocatedForwardSuccess
import DGamma.CP5L3R60CapturedPushAt
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Genuine recovery for a projected native step: use CP4 at the observed
||| isolated success, then substitute its push by the fixed physical push
||| using Eq. 55. Neither the isolated input nor image is equated to a cut.
public export
0 l3r60NativePushRecovery :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {component : Component key value world error} -> {view : View name (dependencies (componentDependencies component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  (yielded : L3R48LocatedYield nameEq keyEq actor whole component view step rest) ->
  TraceIndependent name key world error value keyEq whole ->
  (isolated, image : EffectState name key value world) ->
  L3R56ForeignPath keyEq actor whole isolated (projectEffectState @{nameEq} (actionBeforeState (atYieldOccurrence yielded))) ->
  (0 ran : runTraceEffectTransformation (TraceGenerator (IteratorForwardGenerator (l3r48IteratorStageAtYield yielded))) isolated = Just image) ->
  PartialRelated (EffectState name key value world) (EffectStateRelated keyEq)
    (accumulatorRuntimeEffectMap nameEq keyEq actor
      (pushLocalUndo @{keyEq} (componentProvisions component) (atYieldPriorUndo yielded)
        (stageInverse (nativeEvaluation (atYieldNative yielded)))) image)
    (accumulatorRuntimeEffectMap nameEq keyEq actor (atYieldPriorUndo yielded) isolated)
l3r60NativePushRecovery {name} {key} {world} {value} {nameEq} {keyEq} {actor} {component} {step}
    yielded independent isolated image path ran =
  case l3r57LocatedForwardSuccess yielded isolated image ran of
    (cap ** next ** moved ** (resolved, ranStep, installed)) =>
      case installed of
        Refl => replace {p = \seen => PartialRelated (EffectState name key value world) (EffectStateRelated keyEq)
          (Just (setEffectTable @{nameEq} actor (ownedValues (localTable seen))
            (setEffectAmbient (localWorld seen) (setEffectTable @{nameEq} actor (ownedValues (localTable next))
              (setEffectAmbient (localWorld next) isolated)))))
          (accumulatorRuntimeEffectMap nameEq keyEq actor (atYieldPriorUndo yielded) isolated)}
          (l3r60CapturedPushAt yielded independent isolated path cap next moved resolved ranStep
            (l3r50AnchorLocalInput keyEq (componentProvisions component) actor
              (setEffectTable @{nameEq} actor (ownedValues (localTable next)) (setEffectAmbient (localWorld next) isolated))))
          (successfulPushEffectRecovery nameEq keyEq actor (componentProvisions component) (atYieldPriorUndo yielded)
            step cap isolated next moved ranStep)

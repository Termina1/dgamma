module DGamma.CP5L3R61NativePushRecovery

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RecoverySelectedEffect
import DGamma.CP5L3R50AnchorLocalInput
import DGamma.CP5L3R56ForeignPath
import DGamma.CP5L3R61CapturedPushAt
import DGamma.CP5L3R61Evaluated
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61ForwardTransformation
import DGamma.CP5L3R61IsolatedSuccess
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Use CP4's one-step recovery at the observed isolated success, then
||| replace the moved inverse by the exact physical push pointwise.
public export
0 l3r61NativePushRecovery :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (label : L3R61Forward whole) -> TraceIndependent name key world error value (forwardKeyEq label) whole ->
  (isolated, image : EffectState name key value world) ->
  L3R56ForeignPath (forwardKeyEq label) (forwardActor label) whole isolated
    (projectEffectState @{forwardNameEq label} (actionBeforeState (forwardOccurrence label))) ->
  (0 ran : runTraceEffectTransformation (l3r61ForwardTransformation label) isolated = Just image) ->
  PartialRelated (EffectState name key value world) (EffectStateRelated (forwardKeyEq label))
    (accumulatorRuntimeEffectMap (forwardNameEq label) (forwardKeyEq label) (forwardActor label)
      (pushLocalUndo @{forwardKeyEq label} (componentProvisions (forwardComponent label)) (forwardPriorUndo label)
        (snd (l3r61Evaluated label))) image)
    (accumulatorRuntimeEffectMap (forwardNameEq label) (forwardKeyEq label) (forwardActor label) (forwardPriorUndo label) isolated)
l3r61NativePushRecovery {name} {key} {world} {value} label independent isolated image path ran =
  case l3r61IsolatedSuccess label independent isolated image path ran of
    (cap ** next ** moved ** (resolved, ranStep, installed)) =>
      case installed of
        Refl => replace {p = \seen => PartialRelated (EffectState name key value world) (EffectStateRelated (forwardKeyEq label))
          (Just (setEffectTable @{forwardNameEq label} (forwardActor label) (ownedValues (localTable seen))
            (setEffectAmbient (localWorld seen) (setEffectTable @{forwardNameEq label} (forwardActor label) (ownedValues (localTable next))
              (setEffectAmbient (localWorld next) isolated)))))
          (accumulatorRuntimeEffectMap (forwardNameEq label) (forwardKeyEq label) (forwardActor label) (forwardPriorUndo label) isolated)}
          (l3r61CapturedPushAt label independent isolated path cap next moved resolved ranStep
            (l3r50AnchorLocalInput (forwardKeyEq label) (componentProvisions (forwardComponent label)) (forwardActor label)
              (setEffectTable @{forwardNameEq label} (forwardActor label) (ownedValues (localTable next)) (setEffectAmbient (localWorld next) isolated))))
          (successfulPushEffectRecovery (forwardNameEq label) (forwardKeyEq label) (forwardActor label)
            (componentProvisions (forwardComponent label)) (forwardPriorUndo label) (forwardStep label) cap isolated next moved ranStep)

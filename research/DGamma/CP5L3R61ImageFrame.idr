module DGamma.CP5L3R61ImageFrame

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R48StageYield
import DGamma.CP5L3R60LandingCapture
import DGamma.CP5L3R60LandingFrame
import DGamma.CP5L3R57NativeYieldFrame
import DGamma.CP5L3R61Capture
import DGamma.CP5L3R61Evaluated
import DGamma.CP5L3R61Forward
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Exact bridge from the callback image at its native input to the
||| actual checked target, including the Unloading landing destination.
public export
0 l3r61ImageFrame :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (label : L3R61Forward whole) ->
  EffectStateRelated (forwardKeyEq label)
    (setEffectTable @{forwardNameEq label} (forwardActor label) (ownedValues (localTable (fst (l3r61Evaluated label))))
      (setEffectAmbient (localWorld (fst (l3r61Evaluated label)))
        (projectEffectState @{forwardNameEq label} (actionBeforeState (forwardOccurrence label)))))
    (projectEffectState @{forwardNameEq label} (actionAfterState (forwardOccurrence label)))
l3r61ImageFrame (MkL3R61Forward _ _ _ _ _ _ _ _ _ (L3R61Matched _ _ _ _ _ _ _ _ _ native) _) =
  l3r57NativeYieldFrame native
l3r61ImageFrame (MkL3R61Forward _ _ _ _ _ _ _ _ _ (L3R61Landing _ _ _ _ _ _ _ _ _ native _) _) =
  l3r60LandingFrame native

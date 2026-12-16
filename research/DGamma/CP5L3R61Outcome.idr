module DGamma.CP5L3R61Outcome

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48IteratorOutcomeAtOrigin
import DGamma.CP5L3R48LocatedYield
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R48StageYield
import DGamma.CP5L3R60LandingCapture
import DGamma.CP5L3R60LandingOutcome
import DGamma.CP5L3R61Capture
import DGamma.CP5L3R61Evaluated
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Stage
import DGamma.Metatheory

%default total
%unbound_implicits off

||| The stage at its original physical input yields the observed fixed
||| inverse, image and literal Def. 60 continuation in both native arms.
public export
0 l3r61Outcome :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (label : L3R61Forward whole) ->
  iteratorStageOutcome (l3r61Stage label) (projectEffectState @{forwardNameEq label} (actionBeforeState (forwardOccurrence label))) =
  Just (IteratorYielded
    (setEffectTable @{forwardNameEq label} (forwardActor label) (ownedValues (localTable (fst (l3r61Evaluated label))))
      (setEffectAmbient (localWorld (fst (l3r61Evaluated label)))
        (projectEffectState @{forwardNameEq label} (actionBeforeState (forwardOccurrence label)))))
    (yieldedInverseEffectMap (forwardNameEq label) (forwardKeyEq label) (forwardActor label)
      (componentProvisions (forwardComponent label)) (snd (l3r61Evaluated label)))
    (MkIteratorContinuation (forwardRest label)))
l3r61Outcome (MkL3R61Forward _ _ _ _ _ _ _ located priorUndo (L3R61Matched _ _ _ _ _ _ _ _ _ native) _) =
  l3r48IteratorOutcomeAtOrigin (MkL3R48LocatedYield located priorUndo native)
l3r61Outcome (MkL3R61Forward _ _ _ _ _ _ _ located _ (L3R61Landing _ _ _ _ _ _ _ _ _ native edge) _) =
  l3r60LandingOutcome located native edge

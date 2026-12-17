module DGamma.CP5L3R61OutcomeData

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48IteratorStageAtYield
import DGamma.CP5L3R48LocatedYield
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R60LandingCapture
import DGamma.CP5L3R60LandingStage
import DGamma.CP5L3R61Capture
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Stage
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Forget only the stage's physical proofs when computing its outcome.
||| Its component, view, head, and continuation are never reselected.
public export
0 l3r61OutcomeData :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (label : L3R61Forward whole) -> (input : EffectState name key value world) ->
  iteratorStageOutcome (l3r61Stage label) input =
  iteratorStageOutcomeComponentData (forwardNameEq label) (forwardKeyEq label) (forwardActor label)
    (forwardComponent label) (forwardView label) (forwardStep label) (forwardRest label) input
l3r61OutcomeData (MkL3R61Forward _ _ _ _ _ _ _ _ _ (L3R61Matched _ _ _ _ _ _ _ _ _ _) _) input = Refl
l3r61OutcomeData (MkL3R61Forward _ _ _ _ _ _ _ _ _ (L3R61Landing _ _ _ _ _ _ _ _ _ _ _) _) input = Refl

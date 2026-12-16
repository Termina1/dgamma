module DGamma.CP5L3R61Evaluated

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R48StageYield
import DGamma.CP5L3R60LandingCapture
import DGamma.CP5L3R61Capture
import DGamma.CP5L3R61Forward
import DGamma.Metatheory

%default total
%unbound_implicits off

||| The physical callback image and the exact fixed inverse it returned.
public export
0 l3r61Evaluated :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (label : L3R61Forward whole) ->
  (LocalState key value world (componentProvisions (forwardComponent label)),
   LocalState key value world (componentProvisions (forwardComponent label)) ->
     LocalState key value world (componentProvisions (forwardComponent label)))
l3r61Evaluated (MkL3R61Forward _ _ _ _ _ _ _ _ _ (L3R61Matched _ _ _ _ _ _ _ _ _ native) _) =
  (stageAfter (nativeEvaluation native), stageInverse (nativeEvaluation native))
l3r61Evaluated (MkL3R61Forward _ _ _ _ _ _ _ _ _ (L3R61Landing _ _ _ _ _ _ _ _ _ native _) _) =
  (stageAfter (landingYield native), stageInverse (landingYield native))

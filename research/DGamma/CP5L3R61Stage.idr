module DGamma.CP5L3R61Stage

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R48IteratorStageAtYield
import DGamma.CP5L3R48LocatedYield
import DGamma.CP5L3R60LandingCapture
import DGamma.CP5L3R60LandingStage
import DGamma.CP5L3R61Capture
import DGamma.CP5L3R61Forward
import DGamma.Metatheory

%default total
%unbound_implicits off

||| The generated map's iterator is the literal executed head in both arms.
||| Its continuation in Eq. 55 does not witness a later physical execution.
public export
0 l3r61Stage :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (label : L3R61Forward whole) -> IteratorStage name key world error value (forwardActor label) whole
l3r61Stage (MkL3R61Forward nameEq keyEq actor component view step rest located priorUndo
    (L3R61Matched _ _ _ _ _ _ _ _ _ native) stamp) =
  l3r48IteratorStageAtYield (MkL3R48LocatedYield located priorUndo native)
l3r61Stage (MkL3R61Forward nameEq keyEq actor component view step rest located priorUndo
    (L3R61Landing _ _ _ _ _ _ _ _ _ native edge) stamp) =
  l3r60LandingStage located native edge

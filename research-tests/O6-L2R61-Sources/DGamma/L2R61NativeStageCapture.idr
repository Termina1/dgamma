module DGamma.L2R61NativeStageCapture

import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory

%default total
%unbound_implicits off

||| The inverse origin here is the stage's own reached input state,
||| projected using the very dictionary of its native checked edge.
public export
0 nativeStageCapture : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {trace : Transitions first last} -> {actor : name} ->
  IteratorStage name key world error value actor trace -> EffectState name key value world
nativeStageCapture (StageFromAdvance {before} ne _ _ _ _ _ _ _ _ _ _ _ _ _ _) = projectEffectState @{ne} before

module DGamma.CP5L3R60UnloadPhysical

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionFrameCore
import DGamma.CP4DeletionFrames
import DGamma.CP5L3R51DefinedAgainstJust
import DGamma.CP5L3R60Unload
import DGamma.CP5L3R60UnloadTransformation
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 l3r60UnloadPhysical :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (keyEq : DecEq key) -> (label : L3R60Unload whole) ->
  (image : EffectState name key value world **
    (runTraceEffectTransformation (l3r60UnloadTransformation label)
       (projectEffectState @{unloadNameEq label} (actionBeforeState (unloadAt label))) = Just image,
     EffectStateRelated keyEq image
       (projectEffectState @{unloadNameEq label} (actionAfterState (unloadAt label)))))
l3r60UnloadPhysical keyEq label =
  case actualTransitionEffectFrame (unloadNameEq label) (unloadKeyEq label)
       (LUnload (unloadActor label)) LUnloadTag (actionBeforeState (unloadAt label))
       (actionAfterState (unloadAt label)) (unloadEquation (unloadNative label)) of
    MkActualEffectFrame framed => case l3r51DefinedAgainstJust framed of
      (image ** (runs, related)) => (image ** (runs, MkEffectStateRelated (ambientExact related) (tablesExact related)))

module DGamma.CP5L3R60CloseAtRelated

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Core
import DGamma.CP3
import DGamma.CP4RecoveryEffectRespect
import DGamma.CP5L3R51DefinedAgainstJust
import DGamma.CP5L3R60Unload
import DGamma.CP5L3R60UnloadPhysical
import DGamma.CP5L3R60UnloadRespects
import DGamma.CP5L3R60UnloadTransformation
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Use the real Unload at the reached projected prefix. The closing
||| transformation is applied here but is not retained in the word.
public export
0 l3r60CloseAtRelated :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (keyEq : DecEq key) -> (label : L3R60Unload whole) -> (source : EffectState name key value world) ->
  EffectStateRelated keyEq source
    (projectEffectState @{unloadNameEq label} (actionBeforeState (unloadAt label))) ->
  (image : EffectState name key value world **
    (runTraceEffectTransformation (l3r60UnloadTransformation label) source = Just image,
     EffectStateRelated keyEq image
       (projectEffectState @{unloadNameEq label} (actionAfterState (unloadAt label)))))
l3r60CloseAtRelated {name} {key} {world} {value} keyEq label source related =
  case l3r60UnloadPhysical keyEq label of
    (physical ** (actualRan, actualFrame)) =>
      case l3r51DefinedAgainstJust (replace {p = \seen => PartialRelated (EffectState name key value world)
        (EffectStateRelated keyEq) (runTraceEffectTransformation (l3r60UnloadTransformation label) source) seen}
        actualRan (l3r60UnloadRespects keyEq label source _ related)) of
        (image ** (ran, frame)) => (image ** (ran, transitive (EffectStateEquivalence keyEq) frame actualFrame))

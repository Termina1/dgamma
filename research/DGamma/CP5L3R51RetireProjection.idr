module DGamma.CP5L3R51RetireProjection

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4DeletionFrameCore
import DGamma.CP4DeletionFrames
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| A real own retirement can be a retained Frame. Its action generator
||| is identity on effects, irrespective of how the retirement flag changes.
public export
0 l3r51RetireProjection :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) -> (tag : RuleTag) ->
  (before, afterState : SystemState name key value world error) ->
  (0 checked : checkedApplyAction @{nameEq} @{keyEq} (ORetire actor) before = Just (tag, afterState)) ->
  EffectStateRelated keyEq (projectEffectState @{nameEq} before) (projectEffectState @{nameEq} afterState)
l3r51RetireProjection nameEq keyEq actor tag before afterState checked =
  case actualTransitionEffectFrame nameEq keyEq (ORetire actor) tag before afterState checked of
    MkActualEffectFrame (PartialDefined unchanged) => unchanged

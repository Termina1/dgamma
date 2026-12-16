module DGamma.CP5L3R61ProjectionOfIdentity

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4DeletionFrameCore
import DGamma.CP4DeletionFrames
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| A checked edge whose Table-1 map is the identity at its actual input
||| supplies a bridge only. At LRaise or explicit LDivert the identity is
||| definitional; this does not classify an LAdvance with LDivertTag.
public export
0 l3r61ProjectionOfIdentity :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (before, afterState : SystemState name key value world error) ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  (0 checked : checkedApplyAction @{nameEq} @{keyEq} action before = Just (tag, afterState)) ->
  (0 identity : partialEffectMapFor nameEq keyEq action tag before (projectEffectState @{nameEq} before) =
    Just (projectEffectState @{nameEq} before)) ->
  EffectStateRelated keyEq (projectEffectState @{nameEq} before) (projectEffectState @{nameEq} afterState)
l3r61ProjectionOfIdentity {name} {key} {world} {value} nameEq keyEq before afterState action tag checked identity =
  case actualTransitionEffectFrame nameEq keyEq action tag before afterState checked of
    MkActualEffectFrame related =>
      case replace {p = \seen => PartialRelated (EffectState name key value world) (EffectStateRelated keyEq)
        seen (Just (projectEffectState @{nameEq} afterState))} identity related of
        PartialDefined exactFrame => exactFrame

module DGamma.CP5L3R56FramePath

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R51ProjectionDecEq
import DGamma.CP5L3R51RetireProjection
import DGamma.CP5L3R56ForeignPath
import DGamma.CP5L3R56PhysicalForeignPath
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Use the literal R51 Frame classifier. An own retirement contributes
||| a bridge, not a purported foreign generator.
public export
0 l3r56FramePath :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, last, before, afterState : SystemState name key value world error} -> {whole : Transitions first last} ->
  (edge : Transition before afterState) -> (0 occurs : OccursIn edge whole) ->
  (0 role : Either (Not (actor = actionOwner (transitionAction edge))) (transitionAction edge = ORetire actor)) ->
  L3R56ForeignPath keyEq actor whole (projectEffectState @{nameEq} before) (projectEffectState @{nameEq} afterState)
l3r56FramePath nameEq keyEq actor edge occurs (Left foreignActor) =
  l3r56PhysicalForeignPath nameEq keyEq actor edge occurs foreignActor
l3r56FramePath {name} {key} {world} {error} {value} nameEq keyEq actor {before} {afterState}
    (Fired edgeNameEq edgeKeyEq action tag checked) _ (Right ownRetire) = case ownRetire of
  Refl => L3R56Bridge (l3r51ProjectionDecEq keyEq nameEq edgeNameEq before)
    (L3R56Bridge (retireRead (l3r51RetireProjection edgeNameEq edgeKeyEq actor tag before afterState checked))
      (L3R56Bridge (l3r51ProjectionDecEq keyEq edgeNameEq nameEq afterState) L3R56Stay))
  where
    0 retireRead : EffectStateRelated edgeKeyEq (projectEffectState @{edgeNameEq} before) (projectEffectState @{edgeNameEq} afterState) ->
      EffectStateRelated keyEq (projectEffectState @{edgeNameEq} before) (projectEffectState @{edgeNameEq} afterState)
    retireRead (MkEffectStateRelated ambient rows) = MkEffectStateRelated ambient rows

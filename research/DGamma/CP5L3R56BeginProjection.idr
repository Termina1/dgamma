module DGamma.CP5L3R56BeginProjection

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4DeletionFrameCore
import DGamma.CP4DeletionFrames
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| A real checked Begin does not change the full effect projection up
||| to exact ordered tables and ambient, despite changing lifecycle data.
public export
0 l3r56BeginProjection :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {pre, opened : SystemState name key value world error} ->
  BeginStep nameEq keyEq actor pre opened ->
  EffectStateRelated keyEq (projectEffectState @{nameEq} pre) (projectEffectState @{nameEq} opened)
l3r56BeginProjection nameEq keyEq actor {pre} {opened} opening =
  case actualTransitionEffectFrame nameEq keyEq (LBegin actor) LBeginTag pre opened (beginEquation opening) of
    MkActualEffectFrame (PartialDefined unchanged) => unchanged

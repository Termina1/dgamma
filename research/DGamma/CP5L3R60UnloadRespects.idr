module DGamma.CP5L3R60UnloadRespects

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RecoveryEffectRespect
import DGamma.CP5L3R60Unload
import DGamma.CP5L3R60UnloadTransformation
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Extensional input transport for the actual Unload evaluator, with its
||| captured accumulator held fixed at its original physical source.
public export
0 l3r60UnloadRespects :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (keyEq : DecEq key) -> (label : L3R60Unload whole) ->
  EffectPartialMapRespects keyEq (runTraceEffectTransformation (l3r60UnloadTransformation label))
l3r60UnloadRespects {name} {key} {world} {value} keyEq label left right related =
  reindex (partialEffectMapForRespects (unloadNameEq label) (unloadKeyEq label)
    (LUnload (unloadActor label)) LUnloadTag (actionBeforeState (unloadAt label))
    left right (MkEffectStateRelated (ambientExact related) (tablesExact related)))
  where
    0 reindex : {x, y : Maybe (EffectState name key value world)} ->
      PartialRelated (EffectState name key value world) (EffectStateRelated (unloadKeyEq label)) x y ->
      PartialRelated (EffectState name key value world) (EffectStateRelated keyEq) x y
    reindex PartialUndefined = PartialUndefined
    reindex (PartialDefined framed) = PartialDefined (MkEffectStateRelated (ambientExact framed) (tablesExact framed))

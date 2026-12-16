module DGamma.CP5L3R56PathOwnEntries

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4RecoveryForeignEffect
import DGamma.CP5L3R56ForeignPath
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Only the selected table is invariant along the path. Foreign effects
||| may change ambient and any other actor's table.
public export
0 l3r56PathOwnEntries :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {keyEq : DecEq key} -> {actor : name} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {source, target : EffectState name key value world} ->
  L3R56ForeignPath keyEq actor whole source target ->
  bindings (effectTables source actor) = bindings (effectTables target actor)
l3r56PathOwnEntries L3R56Stay = Refl
l3r56PathOwnEntries {actor} (L3R56Bridge related tail) =
  trans (tablesExact related actor) (l3r56PathOwnEntries tail)
l3r56PathOwnEntries {actor} {source}
    (L3R56Actual {middle} before _ nameEq keyEq action tag _ _ foreignActor runs tail) =
  trans (sym (partialEffectMapForForeignPreservesBindings nameEq keyEq actor action foreignActor tag before source middle runs))
    (l3r56PathOwnEntries tail)

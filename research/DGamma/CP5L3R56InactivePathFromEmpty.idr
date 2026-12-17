module DGamma.CP5L3R56InactivePathFromEmpty

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RecoveryModelTrace
import DGamma.CP5L3R56ForeignPath
import DGamma.CP5L3R56PathTrack
import DGamma.CP5L3R56TrackOriginalPrefix
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| From an actual empty registry to any uninstalled cut on the original
||| aligned prefix, still with the whole original tape as generator index.
public export
0 l3r56InactivePathFromEmpty :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {initial, finalState, cut : SystemState name key value world error} ->
  (whole : Transitions initial finalState) -> {prior : Transitions initial cut} ->
  (0 empty : bindings (registry initial) = []) ->
  AlignedTransitions name key world error value nameEq keyEq prior ->
  (0 embedded : OccurrenceEmbedding prior whole) ->
  TraceIndependent name key world error value keyEq whole ->
  (0 inactive : installedAt @{nameEq} actor cut = False) ->
  L3R56ForeignPath keyEq actor whole (projectEffectState @{nameEq} initial) (projectEffectState @{nameEq} cut)
l3r56InactivePathFromEmpty {name} {key} {world} {error} {value} nameEq keyEq actor {initial}
    whole empty aligned embedded independent inactive =
  case l3r56TrackOriginalPrefix nameEq keyEq actor whole aligned embedded independent
    (initialEntries initial empty) (L3R56Waiting (emptyRegistryUninstalled nameEq actor initial empty) L3R56Stay) of
    L3R56Waiting _ path => path
    L3R56InEpisode _ reachedInstalled _ _ => void (uninhabited (trans (sym inactive) reachedInstalled))
  where
    0 initialEntries : (start : SystemState name key value world error) ->
      bindings (registry start) = [] -> bindings (effectTables (projectEffectState @{nameEq} start) actor) = []
    initialEntries (MkSystemState _ (MkCoeffectContext entries _)) noRows = case noRows of
      Refl => Refl

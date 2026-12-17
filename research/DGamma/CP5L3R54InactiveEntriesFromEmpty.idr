module DGamma.CP5L3R54InactiveEntriesFromEmpty

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RecoveryModelTrace
import DGamma.CP5L3R54SeedTrack
import DGamma.CP5L3R54TrackOriginal
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Any selected uninstalled cut reached from an empty registry has an
||| empty effect projection for this actor, including after earlier Unloads
||| or reinsertion. A present Inactive row is not treated as absent.
public export
0 l3r54InactiveEntriesFromEmpty :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, last : SystemState name key value world error} ->
  (whole : Transitions first last) ->
  bindings (registry first) = [] ->
  AlignedTransitions name key world error value nameEq keyEq whole ->
  TraceIndependent name key world error value keyEq whole ->
  installedAt @{nameEq} actor last = False ->
  bindings (effectTables (projectEffectState @{nameEq} last) actor) = []
l3r54InactiveEntriesFromEmpty {name} {key} {world} {error} {value} nameEq keyEq actor {first} {last}
    whole empty aligned independent inactive =
  case l3r54TrackOriginal nameEq keyEq actor whole aligned (identityOccurrenceEmbedding whole) independent
    (L3R54Waiting (emptyRegistryUninstalled nameEq actor first empty) (initialEntries first empty)) of
    L3R54Waiting _ reachedEmpty => reachedEmpty
    L3R54InEpisode _ reachedInstalled _ _ => void (uninhabited (trans (sym inactive) reachedInstalled))
  where
    0 initialEntries : (start : SystemState name key value world error) ->
      bindings (registry start) = [] -> bindings (effectTables (projectEffectState @{nameEq} start) actor) = []
    initialEntries (MkSystemState _ (MkCoeffectContext entries _)) noRows = case noRows of
      Refl => Refl

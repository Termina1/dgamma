module DGamma.CP5L3R54TrackOriginal

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP4RecoveryModelTrace
import DGamma.CP5L3R54SeedTrack
import DGamma.CP5L3R54TrackCheckedClose
import DGamma.CP5L3R54TrackCheckedOpen
import DGamma.CP5L3R54TrackInactiveHop
import DGamma.CP5L3R54TrackInstalledHop
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow every aligned physical edge. The native installation boundary
||| determines whether to carry, open, or recover the selected episode.
public export
0 l3r54TrackOriginal :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, cursor, last : SystemState name key value world error} ->
  (whole : Transitions first last) -> {rest : Transitions cursor last} ->
  AlignedTransitions name key world error value nameEq keyEq rest ->
  OccurrenceEmbedding rest whole -> TraceIndependent name key world error value keyEq whole ->
  L3R54SeedTrack nameEq keyEq actor whole rest ->
  L3R54SeedTrack nameEq keyEq actor whole (NoTransitions {state = last})
l3r54TrackOriginal nameEq keyEq actor whole AlignedEnd _ independent track = track
l3r54TrackOriginal nameEq keyEq actor whole
    (AlignedStep {first = before} {middle = afterState} action tag checked following tail) embedded independent track =
  case installationEvolutionStep nameEq keyEq actor action tag before afterState checked of
    RemainedUninstalled wasInactive becameInactive =>
      l3r54TrackOriginal nameEq keyEq actor whole tail
        (tailOccurrenceEmbedding (Fired {before} {afterState} nameEq keyEq action tag checked) following whole embedded)
        independent (l3r54TrackInactiveHop nameEq keyEq actor action tag checked following wasInactive becameInactive track)
    RemainedInstalled wasInstalled stayedInstalled =>
      l3r54TrackOriginal nameEq keyEq actor whole tail
        (tailOccurrenceEmbedding (Fired {before} {afterState} nameEq keyEq action tag checked) following whole embedded)
        independent (l3r54TrackInstalledHop nameEq keyEq actor action tag checked following wasInstalled stayedInstalled track)
    OpenedInstallation =>
      l3r54TrackOriginal nameEq keyEq actor whole tail
        (tailOccurrenceEmbedding (Fired {before} {afterState} nameEq keyEq (LBegin actor) LBeginTag checked) following whole embedded)
        independent (l3r54TrackCheckedOpen nameEq keyEq actor whole checked following embedded track)
    ClosedInstallation =>
      l3r54TrackOriginal nameEq keyEq actor whole tail
        (tailOccurrenceEmbedding (Fired {before} {afterState} nameEq keyEq (LUnload actor) LUnloadTag checked) following whole embedded)
        independent (l3r54TrackCheckedClose nameEq keyEq actor checked following independent track)

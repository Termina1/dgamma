module DGamma.CP5L3R56TrackOriginalPrefix

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RecoveryModelTrace
import DGamma.CP5L3R56PathTrack
import DGamma.CP5L3R56TrackCheckedClose
import DGamma.CP5L3R56TrackCheckedOpen
import DGamma.CP5L3R56TrackInactiveHop
import DGamma.CP5L3R56TrackInstalledHop
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow any bounded aligned original prefix without trimming the
||| generator universe, including when closing earlier installations.
public export
0 l3r56TrackOriginalPrefix :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {initial, finalState, cursor, bound : SystemState name key value world error} ->
  (whole : Transitions initial finalState) -> {rest : Transitions cursor bound} ->
  AlignedTransitions name key world error value nameEq keyEq rest ->
  (0 embedded : OccurrenceEmbedding rest whole) -> TraceIndependent name key world error value keyEq whole ->
  (0 initiallyEmpty : bindings (effectTables (projectEffectState @{nameEq} initial) actor) = []) ->
  L3R56PathTrack nameEq keyEq actor whole rest ->
  L3R56PathTrack nameEq keyEq actor whole (NoTransitions {state = bound})
l3r56TrackOriginalPrefix nameEq keyEq actor whole AlignedEnd _ independent initiallyEmpty track = track
l3r56TrackOriginalPrefix nameEq keyEq actor whole
    (AlignedStep {first = before} {middle = afterState} action tag checked following tail) embedded independent initiallyEmpty track =
  case installationEvolutionStep nameEq keyEq actor action tag before afterState checked of
    RemainedUninstalled wasInactive becameInactive =>
      l3r56TrackOriginalPrefix nameEq keyEq actor whole tail
        (tailOccurrenceEmbedding (Fired {before} {afterState} nameEq keyEq action tag checked) following whole embedded)
        independent initiallyEmpty (l3r56TrackInactiveHop nameEq keyEq actor action tag checked following
          (embedded (Fired {before} {afterState} nameEq keyEq action tag checked) OccursHere)
          initiallyEmpty wasInactive becameInactive track)
    RemainedInstalled wasInstalled stayedInstalled =>
      l3r56TrackOriginalPrefix nameEq keyEq actor whole tail
        (tailOccurrenceEmbedding (Fired {before} {afterState} nameEq keyEq action tag checked) following whole embedded)
        independent initiallyEmpty (l3r56TrackInstalledHop nameEq keyEq actor action tag checked following wasInstalled stayedInstalled track)
    OpenedInstallation =>
      l3r56TrackOriginalPrefix nameEq keyEq actor whole tail
        (tailOccurrenceEmbedding (Fired {before} {afterState} nameEq keyEq (LBegin actor) LBeginTag checked) following whole embedded)
        independent initiallyEmpty (l3r56TrackCheckedOpen nameEq keyEq actor whole checked following embedded track)
    ClosedInstallation =>
      l3r56TrackOriginalPrefix nameEq keyEq actor whole tail
        (tailOccurrenceEmbedding (Fired {before} {afterState} nameEq keyEq (LUnload actor) LUnloadTag checked) following whole embedded)
        independent initiallyEmpty (l3r56TrackCheckedClose nameEq keyEq actor checked following independent track)

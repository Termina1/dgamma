module DGamma.CP5ReachedEmptyRows

import DGamma.CP5ReachedOwnRecovery
import DGamma.CP5ReachedAmbient
import DGamma.CP5TrivialAmbient
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RecoveryModelTrace
import DGamma.CP4TerminalRecovery
import DGamma.CP5L3R54AppendHopEmbedding
import DGamma.CP5L3R54SeedTrack
import DGamma.Metatheory
import Decidable.Equality
import DGamma.CP5L3R54TrackCheckedOpen
import DGamma.CP5L3R54TrackInactiveHop
import DGamma.CP5L3R54TrackInstalledHop

%default total
%unbound_implicits off

||| Close the tracked episode with this actual checked Unload. Recovery,
||| not an unchecked clear or a syntactic empty seed, returns to waiting.
0 reachedTrackCheckedClose :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, before, afterState, last : SystemState name key value world error} ->
  {whole : Transitions first last} ->
  (checked : checkedApplyAction @{nameEq} @{keyEq} (LUnload actor) before = Just (LUnloadTag, afterState)) ->
  (rest : Transitions afterState last) ->
  TraceNoAmbientWrites whole ->
  L3R54SeedTrack nameEq keyEq actor {cursor = before} whole
    (MoreTransitions (Fired {before} {afterState} nameEq keyEq (LUnload actor) LUnloadTag checked) rest) ->
  L3R54SeedTrack nameEq keyEq actor {cursor = afterState} whole rest
reachedTrackCheckedClose {name} {key} {world} {error} {value} nameEq keyEq actor {before} {afterState} {whole}
    checked rest silent track =
  case lUnloadBoundary nameEq keyEq actor before afterState LUnloadTag
    (checkedActionProjects nameEq keyEq (LUnload actor) before afterState LUnloadTag checked) of
    (_, wasInstalled, becameInactive) => case track of
      L3R54Waiting inactive _ => void (uninhabited (trans (sym inactive) wasInstalled))
      L3R54InEpisode {pre} episode _ empty embedded =>
        restore {pre} becameInactive empty
          (MkClosedEpisode (episodeStartState episode) before (opening episode)
            (inside episode) (insideInstalled episode) (MkUnloadStep checked))
          (l3r54AppendHopEmbedding {whole} (inside episode)
            (Fired {before} {afterState} nameEq keyEq (LUnload actor) LUnloadTag checked) rest embedded)
  where
    0 restore : {pre : SystemState name key value world error} ->
      installedAt @{nameEq} actor afterState = False ->
      bindings (effectTables (projectEffectState @{nameEq} pre) actor) = [] ->
      (closed : ClosedEpisode name key world error value nameEq keyEq actor pre afterState) ->
      OccurrenceEmbedding (appendTransitions (closedTransitions closed) rest) whole ->
      L3R54SeedTrack nameEq keyEq actor {cursor = afterState} whole rest
    restore inactive empty closed embedded =
      L3R54Waiting inactive (trans (sym (reachedClosedOwnRecovery nameEq keyEq actor whole closed
        (\hop, occurs => embedded hop (appendLeftOccurrenceEmbedding (closedTransitions closed) rest hop occurs)) silent)) empty)

||| Follow every aligned physical edge. The native installation boundary
||| determines whether to carry, open, or recover the selected episode.
0 reachedTrackOriginal :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, cursor, last : SystemState name key value world error} ->
  (whole : Transitions first last) -> {rest : Transitions cursor last} ->
  AlignedTransitions name key world error value nameEq keyEq rest ->
  OccurrenceEmbedding rest whole -> TraceNoAmbientWrites whole ->
  L3R54SeedTrack nameEq keyEq actor whole rest ->
  L3R54SeedTrack nameEq keyEq actor whole (NoTransitions {state = last})
reachedTrackOriginal nameEq keyEq actor whole AlignedEnd _ silent track = track
reachedTrackOriginal nameEq keyEq actor whole
    (AlignedStep {first = before} {middle = afterState} action tag checked following tail) embedded silent track =
  case installationEvolutionStep nameEq keyEq actor action tag before afterState checked of
    RemainedUninstalled wasInactive becameInactive =>
      reachedTrackOriginal nameEq keyEq actor whole tail
        (tailOccurrenceEmbedding (Fired {before} {afterState} nameEq keyEq action tag checked) following whole embedded)
        silent (l3r54TrackInactiveHop nameEq keyEq actor action tag checked following wasInactive becameInactive track)
    RemainedInstalled wasInstalled stayedInstalled =>
      reachedTrackOriginal nameEq keyEq actor whole tail
        (tailOccurrenceEmbedding (Fired {before} {afterState} nameEq keyEq action tag checked) following whole embedded)
        silent (l3r54TrackInstalledHop nameEq keyEq actor action tag checked following wasInstalled stayedInstalled track)
    OpenedInstallation =>
      reachedTrackOriginal nameEq keyEq actor whole tail
        (tailOccurrenceEmbedding (Fired {before} {afterState} nameEq keyEq (LBegin actor) LBeginTag checked) following whole embedded)
        silent (l3r54TrackCheckedOpen nameEq keyEq actor whole checked following embedded track)
    ClosedInstallation =>
      reachedTrackOriginal nameEq keyEq actor whole tail
        (tailOccurrenceEmbedding (Fired {before} {afterState} nameEq keyEq (LUnload actor) LUnloadTag checked) following whole embedded)
        silent (reachedTrackCheckedClose nameEq keyEq actor checked following silent track)

||| Any selected uninstalled cut reached from an empty registry has an
||| empty effect projection for this actor, including after earlier Unloads
||| or reinsertion. A present Inactive row is not treated as absent.
public export
0 reachedInactiveEntriesFromEmpty :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, last : SystemState name key value world error} ->
  (whole : Transitions first last) ->
  bindings (registry first) = [] ->
  AlignedTransitions name key world error value nameEq keyEq whole ->
  TraceNoAmbientWrites whole ->
  installedAt @{nameEq} actor last = False ->
  bindings (effectTables (projectEffectState @{nameEq} last) actor) = []
reachedInactiveEntriesFromEmpty {name} {key} {world} {error} {value} nameEq keyEq actor {first} {last}
    whole empty aligned silent inactive =
  case reachedTrackOriginal nameEq keyEq actor whole aligned (identityOccurrenceEmbedding whole) silent
    (L3R54Waiting (emptyRegistryUninstalled nameEq actor first empty) (initialEntries first empty)) of
    L3R54Waiting _ reachedEmpty => reachedEmpty
    L3R54InEpisode _ reachedInstalled _ _ => void (uninhabited (trans (sym inactive) reachedInstalled))
  where
    0 initialEntries : (start : SystemState name key value world error) ->
      bindings (registry start) = [] -> bindings (effectTables (projectEffectState @{nameEq} start) actor) = []
    initialEntries (MkSystemState _ (MkCoeffectContext entries _)) noRows = case noRows of
      Refl => Refl

||| For the named native last Begin, read the empty pre-Begin projection
||| from its actual prefix, not from a first-episode restriction.
public export
0 reachedLastOpeningOwnEntries :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, last : SystemState name key value world error} -> {tape : Transitions first last} ->
  (opening : LastOpeningResult name key world error value nameEq keyEq actor tape) ->
  bindings (registry first) = [] ->
  AlignedTransitions name key world error value nameEq keyEq tape ->
  TraceNoAmbientWrites tape ->
  bindings (effectTables (projectEffectState @{nameEq} (openingPreStart opening)) actor) = []
reachedLastOpeningOwnEntries {name} {key} {world} {error} {value} nameEq keyEq actor
    (MkLastOpeningResult pre opened prior begin later split _) empty aligned silent =
  case alignedAppendSplit prior (MoreTransitions (beginTransition begin) later)
    (replace {p = AlignedTransitions name key world error value nameEq keyEq} (sym split) aligned) of
    (priorAligned, _) => case lBeginBoundary nameEq keyEq actor pre opened LBeginTag (beginEquation begin) of
      (_, inactive, _) => reachedInactiveEntriesFromEmpty nameEq keyEq actor prior empty priorAligned
        (noAmbientWritesUnderEmbedding (\hop, occurs => replace {p = OccursIn hop} split
          (appendLeftOccurrenceEmbedding prior (MoreTransitions (beginTransition begin) later) hop occurs)) silent)
        inactive

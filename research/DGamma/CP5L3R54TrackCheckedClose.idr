module DGamma.CP5L3R54TrackCheckedClose

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RecoveryModelTrace
import DGamma.CP4TerminalRecovery
import DGamma.CP5L3R54AppendHopEmbedding
import DGamma.CP5L3R54OriginalClosedRestore
import DGamma.CP5L3R54SeedTrack
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Close the tracked episode with this actual checked Unload. Recovery,
||| not an unchecked clear or a syntactic empty seed, returns to waiting.
public export
0 l3r54TrackCheckedClose :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, before, afterState, last : SystemState name key value world error} ->
  {whole : Transitions first last} ->
  (checked : checkedApplyAction @{nameEq} @{keyEq} (LUnload actor) before = Just (LUnloadTag, afterState)) ->
  (rest : Transitions afterState last) ->
  TraceIndependent name key world error value keyEq whole ->
  L3R54SeedTrack nameEq keyEq actor {cursor = before} whole
    (MoreTransitions (Fired {before} {afterState} nameEq keyEq (LUnload actor) LUnloadTag checked) rest) ->
  L3R54SeedTrack nameEq keyEq actor {cursor = afterState} whole rest
l3r54TrackCheckedClose {name} {key} {world} {error} {value} nameEq keyEq actor {before} {afterState} {whole}
    checked rest independent track =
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
      L3R54Waiting inactive (trans (sym (l3r54OriginalClosedRestore nameEq keyEq actor closed
        (\hop, occurs => embedded hop (appendLeftOccurrenceEmbedding (closedTransitions closed) rest hop occurs)) independent)) empty)

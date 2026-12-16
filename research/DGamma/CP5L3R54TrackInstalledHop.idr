module DGamma.CP5L3R54TrackInstalledHop

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP4RecoveryModelTrace
import DGamma.CP5L3R54AppendHopEmbedding
import DGamma.CP5L3R54SeedTrack
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Between two installed cuts the same episode stays open, admitting this
||| exact checked edge into its body; no callback observation is compared.
public export
0 l3r54TrackInstalledHop :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, before, afterState, last : SystemState name key value world error} ->
  {whole : Transitions first last} ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  (checked : checkedApplyAction @{nameEq} @{keyEq} action before = Just (tag, afterState)) ->
  (rest : Transitions afterState last) ->
  installedAt @{nameEq} actor before = True -> installedAt @{nameEq} actor afterState = True ->
  L3R54SeedTrack nameEq keyEq actor {cursor = before} whole
    (MoreTransitions (Fired {before} {afterState} nameEq keyEq action tag checked) rest) ->
  L3R54SeedTrack nameEq keyEq actor {cursor = afterState} whole rest
l3r54TrackInstalledHop nameEq keyEq actor action tag checked rest wasInstalled nowInstalled (L3R54Waiting inactive _) =
  void (uninhabited (trans (sym inactive) wasInstalled))
l3r54TrackInstalledHop nameEq keyEq actor {before} {afterState} {whole} action tag checked rest wasInstalled nowInstalled
    (L3R54InEpisode episode _ empty embedded) =
  L3R54InEpisode
    (MkEpisodePrefix (episodeStartState episode) (opening episode)
      (appendTransitions (inside episode) (MoreTransitions (Fired {before} {afterState} nameEq keyEq action tag checked) NoTransitions))
      (appendInstalledTrace (inside episode) (MoreTransitions (Fired {before} {afterState} nameEq keyEq action tag checked) NoTransitions)
        (insideInstalled episode) (InstalledStep action tag checked NoTransitions wasInstalled (InstalledEnd nowInstalled))))
    nowInstalled empty (l3r54AppendHopEmbedding {whole} (inside episode) (Fired {before} {afterState} nameEq keyEq action tag checked) rest embedded)

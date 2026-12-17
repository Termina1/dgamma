module DGamma.CP5L3R56TrackInstalledHop

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP4RecoveryModelTrace
import DGamma.CP5L3R56PathTrack
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Extend the pending native episode without changing the saved path to
||| pre-Begin. The remaining bounded suffix keeps its full-tape embedding.
public export
0 l3r56TrackInstalledHop :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {initial, before, afterState, bound, finalState : SystemState name key value world error} ->
  {whole : Transitions initial finalState} ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  (checked : checkedApplyAction @{nameEq} @{keyEq} action before = Just (tag, afterState)) ->
  (rest : Transitions afterState bound) ->
  installedAt @{nameEq} actor before = True -> installedAt @{nameEq} actor afterState = True ->
  L3R56PathTrack nameEq keyEq actor {cursor = before} whole
    (MoreTransitions (Fired {before} {afterState} nameEq keyEq action tag checked) rest) ->
  L3R56PathTrack nameEq keyEq actor {cursor = afterState} whole rest
l3r56TrackInstalledHop nameEq keyEq actor action tag checked rest wasInstalled nowInstalled (L3R56Waiting inactive _) =
  void (uninhabited (trans (sym inactive) wasInstalled))
l3r56TrackInstalledHop nameEq keyEq actor {before} {afterState} {whole} action tag checked rest wasInstalled nowInstalled
    (L3R56InEpisode episode _ path embedded) =
  L3R56InEpisode
    (MkEpisodePrefix (episodeStartState episode) (opening episode)
      (appendTransitions (inside episode) (MoreTransitions (Fired {before} {afterState} nameEq keyEq action tag checked) NoTransitions))
      (appendInstalledTrace (inside episode) (MoreTransitions (Fired {before} {afterState} nameEq keyEq action tag checked) NoTransitions)
        (insideInstalled episode) (InstalledStep action tag checked NoTransitions wasInstalled (InstalledEnd nowInstalled))))
    nowInstalled path (replace {p = \segment => OccurrenceEmbedding segment whole}
      (sym (appendTransitionsAssociative (inside episode)
        (MoreTransitions (Fired {before} {afterState} nameEq keyEq action tag checked) NoTransitions) rest)) embedded)

module DGamma.CP5L3R54TrackCheckedOpen

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RecoveryModelTrace
import DGamma.CP5L3R54SeedTrack
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Record the native Begin and empty pre-Begin read as a new episode.
public export
0 l3r54TrackCheckedOpen :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, before, afterState, last : SystemState name key value world error} ->
  (whole : Transitions first last) ->
  (checked : checkedApplyAction @{nameEq} @{keyEq} (LBegin actor) before = Just (LBeginTag, afterState)) ->
  (rest : Transitions afterState last) ->
  OccurrenceEmbedding (MoreTransitions (Fired {before} {afterState} nameEq keyEq (LBegin actor) LBeginTag checked) rest) whole ->
  L3R54SeedTrack nameEq keyEq actor {cursor = before} whole
    (MoreTransitions (Fired {before} {afterState} nameEq keyEq (LBegin actor) LBeginTag checked) rest) ->
  L3R54SeedTrack nameEq keyEq actor {cursor = afterState} whole rest
l3r54TrackCheckedOpen nameEq keyEq actor {before} {afterState} whole checked rest embedded track =
  case lBeginBoundary nameEq keyEq actor before afterState LBeginTag checked of
    (_, wasInactive, becameInstalled) => case track of
      L3R54Waiting _ empty => L3R54InEpisode {pre = before}
        (MkEpisodePrefix afterState (MkBeginStep checked) NoTransitions (InstalledEnd becameInstalled))
        becameInstalled empty
        (tailOccurrenceEmbedding (Fired {before} {afterState} nameEq keyEq (LBegin actor) LBeginTag checked) rest whole embedded)
      L3R54InEpisode _ oldInstalled _ _ => void (uninhabited (trans (sym wasInactive) oldInstalled))

module DGamma.CP5L3R54TrackInactiveHop

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R54ForeignOwnEntries
import DGamma.CP5L3R54InactiveOwnerStep
import DGamma.CP5L3R54SeedTrack
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow an actual step between two uninstalled cuts, using the same
||| dictionary as the transition to distinguish foreign from own changes.
public export
0 l3r54TrackInactiveHop :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, before, afterState, last : SystemState name key value world error} ->
  {whole : Transitions first last} ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  (checked : checkedApplyAction @{nameEq} @{keyEq} action before = Just (tag, afterState)) ->
  (rest : Transitions afterState last) ->
  installedAt @{nameEq} actor before = False -> installedAt @{nameEq} actor afterState = False ->
  L3R54SeedTrack nameEq keyEq actor {cursor = before} whole
    (MoreTransitions (Fired {before} {afterState} nameEq keyEq action tag checked) rest) ->
  L3R54SeedTrack nameEq keyEq actor {cursor = afterState} whole rest
l3r54TrackInactiveHop nameEq keyEq actor {before} {afterState} action tag checked rest wasInactive becameInactive
    (L3R54Waiting _ empty) = case decEq @{nameEq} actor (actionOwner action) of
  No different => L3R54Waiting becameInactive
    (trans (sym (l3r54ForeignOwnEntries nameEq keyEq actor action tag checked different)) empty)
  Yes same => L3R54Waiting becameInactive
    (replace {p = \selected => bindings (effectTables (projectEffectState @{nameEq} afterState) selected) = []}
      (sym same) (l3r54InactiveOwnerStep nameEq keyEq action tag checked
        (replace {p = \selected => installedAt @{nameEq} selected before = False} same wasInactive)
        (replace {p = \selected => bindings (effectTables (projectEffectState @{nameEq} before) selected) = []} same empty)))
l3r54TrackInactiveHop nameEq keyEq actor action tag checked rest wasInactive becameInactive
    (L3R54InEpisode _ wasInstalled _ _) = void (uninhabited (trans (sym wasInactive) wasInstalled))

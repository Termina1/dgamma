module DGamma.CP5L3R56TrackInactiveHop

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R56ComposePath
import DGamma.CP5L3R56ForeignPath
import DGamma.CP5L3R56InactiveOwnProjection
import DGamma.CP5L3R56PathOwnEntries
import DGamma.CP5L3R56PathTrack
import DGamma.CP5L3R56PhysicalForeignPath
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Between inactive cuts extend by the physical foreign generator or
||| the neutral own projection. The existing path carries initial empty
||| own entries to this cut; the proof does not assume the row is absent.
public export
0 l3r56TrackInactiveHop :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {initial, finalState, before, afterState, bound : SystemState name key value world error} ->
  {whole : Transitions initial finalState} ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  (checked : checkedApplyAction @{nameEq} @{keyEq} action before = Just (tag, afterState)) ->
  (rest : Transitions afterState bound) ->
  (0 occurs : OccursIn (Fired {before} {afterState} nameEq keyEq action tag checked) whole) ->
  (0 initiallyEmpty : bindings (effectTables (projectEffectState @{nameEq} initial) actor) = []) ->
  installedAt @{nameEq} actor before = False -> installedAt @{nameEq} actor afterState = False ->
  L3R56PathTrack nameEq keyEq actor whole
    (MoreTransitions (Fired {before} {afterState} nameEq keyEq action tag checked) rest) ->
  L3R56PathTrack nameEq keyEq actor whole rest
l3r56TrackInactiveHop nameEq keyEq actor {before} {afterState} action tag checked rest occurs initiallyEmpty wasInactive becameInactive
    (L3R56Waiting _ path) = case decEq @{nameEq} actor (actionOwner action) of
  No different => L3R56Waiting becameInactive (l3r56ComposePath path
    (l3r56PhysicalForeignPath nameEq keyEq actor (Fired {before} {afterState} nameEq keyEq action tag checked) occurs different))
  Yes same => L3R56Waiting becameInactive (l3r56ComposePath path
    (L3R56Bridge (l3r56InactiveOwnProjection nameEq keyEq action tag checked
      (replace {p = \selected => installedAt @{nameEq} selected before = False} same wasInactive)
      (replace {p = \selected => bindings (effectTables (projectEffectState @{nameEq} before) selected) = []}
        same (trans (sym (l3r56PathOwnEntries path)) initiallyEmpty))) L3R56Stay))
l3r56TrackInactiveHop nameEq keyEq actor action tag checked rest occurs initiallyEmpty wasInactive becameInactive
    (L3R56InEpisode _ wasInstalled _ _) = void (uninhabited (trans (sym wasInactive) wasInstalled))

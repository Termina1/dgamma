module DGamma.CP5L3R56TrackCheckedClose

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP4RecoveryModelTrace
import DGamma.CP4TerminalRecovery
import DGamma.CP5L3R56ClosedPath
import DGamma.CP5L3R56ComposePath
import DGamma.CP5L3R56ForeignPath
import DGamma.CP5L3R56PathTrack
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| The complete episode, including this checked Unload, is embedded
||| before invoking the closed-recovery path, then composed at pre-Begin.
public export
0 l3r56TrackCheckedClose :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {initial, finalState, before, afterState, bound : SystemState name key value world error} ->
  {whole : Transitions initial finalState} ->
  (checked : checkedApplyAction @{nameEq} @{keyEq} (LUnload actor) before = Just (LUnloadTag, afterState)) ->
  (rest : Transitions afterState bound) ->
  TraceIndependent name key world error value keyEq whole ->
  L3R56PathTrack nameEq keyEq actor whole
    (MoreTransitions (Fired {before} {afterState} nameEq keyEq (LUnload actor) LUnloadTag checked) rest) ->
  L3R56PathTrack nameEq keyEq actor whole rest
l3r56TrackCheckedClose {name} {key} {world} {error} {value} nameEq keyEq actor {initial} {before} {afterState} {whole}
    checked rest independent track =
  case lUnloadBoundary nameEq keyEq actor before afterState LUnloadTag
    (checkedActionProjects nameEq keyEq (LUnload actor) before afterState LUnloadTag checked) of
    (_, wasInstalled, becameInactive) => case track of
      L3R56Waiting inactive _ => void (uninhabited (trans (sym inactive) wasInstalled))
      L3R56InEpisode {pre} episode _ path embedded => restore {pre} becameInactive path
        (MkClosedEpisode (episodeStartState episode) before (opening episode)
          (inside episode) (insideInstalled episode) (MkUnloadStep checked))
        (replace {p = \segment => OccurrenceEmbedding segment whole}
          (sym (appendTransitionsAssociative (inside episode)
            (MoreTransitions (Fired {before} {afterState} nameEq keyEq (LUnload actor) LUnloadTag checked) NoTransitions) rest)) embedded)
  where
    0 restore : {pre : SystemState name key value world error} ->
      installedAt @{nameEq} actor afterState = False ->
      L3R56ForeignPath keyEq actor whole (projectEffectState @{nameEq} initial) (projectEffectState @{nameEq} pre) ->
      (closed : ClosedEpisode name key world error value nameEq keyEq actor pre afterState) ->
      OccurrenceEmbedding (appendTransitions (closedTransitions closed) rest) whole ->
      L3R56PathTrack nameEq keyEq actor whole rest
    restore inactive path closed embedded = L3R56Waiting inactive (l3r56ComposePath path
      (l3r56ClosedPath nameEq keyEq actor closed
        (\hop, occurs => embedded hop (appendLeftOccurrenceEmbedding (closedTransitions closed) rest hop occurs)) independent))

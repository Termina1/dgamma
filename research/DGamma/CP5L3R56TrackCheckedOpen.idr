module DGamma.CP5L3R56TrackCheckedOpen

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RecoveryModelTrace
import DGamma.CP5L3R56PathTrack
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Save the path at the exact prestate of the new checked Begin. The
||| native episode begins with its literal post-Begin cut.
public export
0 l3r56TrackCheckedOpen :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {initial, before, afterState, bound, finalState : SystemState name key value world error} ->
  (whole : Transitions initial finalState) ->
  (checked : checkedApplyAction @{nameEq} @{keyEq} (LBegin actor) before = Just (LBeginTag, afterState)) ->
  (rest : Transitions afterState bound) ->
  OccurrenceEmbedding (MoreTransitions (Fired {before} {afterState} nameEq keyEq (LBegin actor) LBeginTag checked) rest) whole ->
  L3R56PathTrack nameEq keyEq actor {cursor = before} whole
    (MoreTransitions (Fired {before} {afterState} nameEq keyEq (LBegin actor) LBeginTag checked) rest) ->
  L3R56PathTrack nameEq keyEq actor {cursor = afterState} whole rest
l3r56TrackCheckedOpen nameEq keyEq actor {before} {afterState} whole checked rest embedded track =
  case lBeginBoundary nameEq keyEq actor before afterState LBeginTag checked of
    (_, wasInactive, becameInstalled) => case track of
      L3R56Waiting _ path => L3R56InEpisode {pre = before}
        (MkEpisodePrefix afterState (MkBeginStep checked) NoTransitions (InstalledEnd becameInstalled))
        becameInstalled path
        (tailOccurrenceEmbedding (Fired {before} {afterState} nameEq keyEq (LBegin actor) LBeginTag checked) rest whole embedded)
      L3R56InEpisode _ oldInstalled _ _ => void (uninhabited (trans (sym wasInactive) oldInstalled))

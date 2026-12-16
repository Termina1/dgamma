module DGamma.CP5L3R62ExtendStamp

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R60EpisodeOrigin
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Extend installation through one actual checked edge. The Begin term
||| is projected unchanged, not scanned independently at the new cut.
public export
0 l3r62ExtendStamp :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, before, afterState, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {physical : Transitions first before} ->
  (stamp : L3R60EpisodeOrigin nameEq keyEq actor whole physical) ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  (0 checked : checkedApplyAction @{nameEq} @{keyEq} action before = Just (tag, afterState)) ->
  (0 reaches : installedAt @{nameEq} actor afterState = True) ->
  (nextStamp : L3R60EpisodeOrigin nameEq keyEq actor whole
    (appendTransitions physical (MoreTransitions (Fired nameEq keyEq action tag checked) NoTransitions)) **
    episodeBegin nextStamp = episodeBegin stamp)
l3r62ExtendStamp {name} {key} {world} {error} {value} {nameEq} {keyEq} {actor} {before} {afterState} {physical}
    stamp action tag checked reaches =
  (MkL3R60EpisodeOrigin (episodeBegin stamp) (episodeBeginCheck stamp) (episodeBeginEdge stamp)
    (appendTransitions (episodeInside stamp) one)
    (appendInstalledTrace (episodeInside stamp) one (episodeInsideInstalled stamp)
      (InstalledStep action tag checked NoTransitions (lastInstalled (episodeInsideInstalled stamp)) (InstalledEnd reaches)))
    (trans (sym (appendTransitionsAssociative (beforeActionOccurrence (episodeBegin stamp))
      (MoreTransitions (locatedTransition (episodeBegin stamp)) (episodeInside stamp)) one))
      (cong (\leading => appendTransitions leading one) (episodePrefixSplit stamp))) ** Refl)
  where
    0 one : Transitions before afterState
    one = MoreTransitions (Fired nameEq keyEq action tag checked) NoTransitions

    0 lastInstalled : {start, end : SystemState name key value world error} -> {tape : Transitions start end} ->
      InstalledTrace name key world error value nameEq keyEq actor tape -> installedAt @{nameEq} actor end = True
    lastInstalled (InstalledEnd found) = found
    lastInstalled (InstalledStep _ _ _ _ _ suffix) = lastInstalled suffix

module DGamma.CP5L3R60StampInsideClosed

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R48InstalledAppendPrefix
import DGamma.CP5L3R60EpisodeOrigin
import DGamma.CP5L3R60LocateInsideClosed
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Produce the Begin-ordinal stamp for a physically located interior edge.
||| Its installed witness is the actual prefix of the original closed span.
public export
0 l3r60StampInsideClosed :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, before, afterState, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (located : LocatedClosedEpisode name key world error value nameEq keyEq actor whole) ->
  (insidePrior : Transitions (closedStartState (locatedEpisode located)) before) ->
  (edge : Transition before afterState) ->
  (insideLater : Transitions afterState (lastInstalledState (locatedEpisode located))) ->
  (0 split : appendTransitions insidePrior (MoreTransitions edge insideLater) = closedInside (locatedEpisode located)) ->
  (action : Action name key value world error) -> (0 read : transitionAction edge = action) ->
  L3R60EpisodeOrigin nameEq keyEq actor whole
    (beforeActionOccurrence (l3r60LocateInsideClosed located insidePrior edge insideLater split action read))
l3r60StampInsideClosed {name} {key} {world} {error} {value} {nameEq} {keyEq} {actor} {whole}
    (MkLocatedClosedEpisode pre afterClose prior closed later outerSplit) insidePrior edge insideLater split action read =
  MkL3R60EpisodeOrigin
    (MkLocatedActionOccurrence pre (closedStartState closed) prior (beginTransition (closedOpening closed))
      (appendTransitions (closedTransitions closed) later) Refl outerSplit)
    (closedOpening closed) Refl insidePrior
    (l3r48InstalledAppendPrefix insidePrior (MoreTransitions edge insideLater)
      (replace {p = InstalledTrace name key world error value nameEq keyEq actor} (sym split) (closedInsideInstalled closed))) Refl

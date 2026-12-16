module DGamma.CP5L3R60LocateInsideClosed

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Lift an exact interior split of a physical closed episode to a full-tape
||| occurrence. The original prefix includes the actual Begin, and the original
||| suffix includes the actual Unload and all its later transitions.
public export
0 l3r60LocateInsideClosed :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, before, afterState, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (located : LocatedClosedEpisode name key world error value nameEq keyEq actor whole) ->
  (insidePrior : Transitions (closedStartState (locatedEpisode located)) before) ->
  (edge : Transition before afterState) ->
  (insideLater : Transitions afterState (lastInstalledState (locatedEpisode located))) ->
  (0 split : appendTransitions insidePrior (MoreTransitions edge insideLater) = closedInside (locatedEpisode located)) ->
  (action : Action name key value world error) -> (0 read : transitionAction edge = action) ->
  LocatedActionOccurrence action whole
l3r60LocateInsideClosed {name} {key} {world} {error} {value} {before} {afterState} {last} {whole}
    (MkLocatedClosedEpisode pre afterClose prior closed later outerSplit) insidePrior edge insideLater split action read =
  MkLocatedActionOccurrence before afterState
    (appendTransitions prior (MoreTransitions (beginTransition (closedOpening closed)) insidePrior)) edge
    (appendTransitions insideLater (MoreTransitions (unloadTransition (closing closed)) later)) read decomposed
  where
    0 decomposed : appendTransitions
      (appendTransitions prior (MoreTransitions (beginTransition (closedOpening closed)) insidePrior))
      (MoreTransitions edge (appendTransitions insideLater (MoreTransitions (unloadTransition (closing closed)) later))) = whole
    decomposed = trans (appendTransitionsAssociative prior
        (MoreTransitions (beginTransition (closedOpening closed)) insidePrior)
        (MoreTransitions edge (appendTransitions insideLater (MoreTransitions (unloadTransition (closing closed)) later))))
      (trans (cong (\segment => appendTransitions prior (MoreTransitions (beginTransition (closedOpening closed)) segment))
        (sym (appendTransitionsAssociative insidePrior (MoreTransitions edge insideLater)
          (MoreTransitions (unloadTransition (closing closed)) later))))
        (trans (cong (\segment => appendTransitions prior (MoreTransitions (beginTransition (closedOpening closed))
          (appendTransitions segment (MoreTransitions (unloadTransition (closing closed)) later)))) split)
          (trans (cong (\segment => appendTransitions prior (MoreTransitions (beginTransition (closedOpening closed)) segment))
            (sym (appendTransitionsAssociative (closedInside closed)
              (MoreTransitions (unloadTransition (closing closed)) NoTransitions) later))) outerSplit)))

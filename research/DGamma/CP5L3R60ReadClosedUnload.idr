module DGamma.CP5L3R60ReadClosedUnload

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R60EpisodeOrigin
import DGamma.CP5L3R60Unload
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the checked unload and its episode stamp from a physical closed
||| episode. Both boundary decompositions are over the untouched whole tape.
public export
0 l3r60ReadClosedUnload :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  LocatedClosedEpisode name key world error value nameEq keyEq actor whole -> L3R60Unload whole
l3r60ReadClosedUnload {name} {key} {world} {error} {value} {nameEq} {keyEq} {actor} {last} {whole}
    (MkLocatedClosedEpisode pre afterClose prior closed later split) =
  MkL3R60Unload nameEq keyEq actor closingAt (closing closed) Refl
    (MkL3R60EpisodeOrigin openingAt (closedOpening closed) Refl (closedInside closed) (closedInsideInstalled closed) Refl)
  where
    0 openingAt : LocatedActionOccurrence (LBegin actor) whole
    openingAt = MkLocatedActionOccurrence pre (closedStartState closed) prior (beginTransition (closedOpening closed))
      (appendTransitions (closedTransitions closed) later) Refl split

    0 closingDecomposition : appendTransitions
      (appendTransitions prior (MoreTransitions (beginTransition (closedOpening closed)) (closedInside closed)))
      (MoreTransitions (unloadTransition (closing closed)) later) = whole
    closingDecomposition = trans (appendTransitionsAssociative prior
        (MoreTransitions (beginTransition (closedOpening closed)) (closedInside closed))
        (MoreTransitions (unloadTransition (closing closed)) later))
      (trans (cong (\segment => appendTransitions prior (MoreTransitions (beginTransition (closedOpening closed)) segment))
        (sym (appendTransitionsAssociative (closedInside closed)
          (MoreTransitions (unloadTransition (closing closed)) NoTransitions) later))) split)

    0 closingAt : LocatedActionOccurrence (LUnload actor) whole
    closingAt = MkLocatedActionOccurrence (lastInstalledState closed) afterClose
      (appendTransitions prior (MoreTransitions (beginTransition (closedOpening closed)) (closedInside closed)))
      (unloadTransition (closing closed)) later Refl closingDecomposition

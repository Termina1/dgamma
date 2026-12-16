module DGamma.CP5L3R60EpisodeOrigin

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| An episode stamp is the literal located checked Begin on the full tape,
||| not the registration generation or the raw actor. The installed segment
||| connects that Begin to the exact physical prefix of the stamped move.
public export
record L3R60EpisodeOrigin
  {name, key, world, error : Type} {value : key -> Type}
  (nameEq : DecEq name) (keyEq : DecEq key) (actor : name)
  {first, cut, last : SystemState name key value world error}
  (whole : Transitions first last) (physicalPrefix : Transitions first cut) where
  constructor MkL3R60EpisodeOrigin
  0 episodeBegin : LocatedActionOccurrence (LBegin actor) whole
  0 episodeBeginCheck : BeginStep nameEq keyEq actor (actionBeforeState episodeBegin) (actionAfterState episodeBegin)
  0 episodeBeginEdge : locatedTransition episodeBegin = beginTransition episodeBeginCheck
  0 episodeInside : Transitions (actionAfterState episodeBegin) cut
  0 episodeInsideInstalled : InstalledTrace name key world error value nameEq keyEq actor episodeInside
  0 episodePrefixSplit : appendTransitions (beforeActionOccurrence episodeBegin)
    (MoreTransitions (locatedTransition episodeBegin) episodeInside) = physicalPrefix

module DGamma.CP5L3R61AdvanceStamp

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R60EpisodeOrigin
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Extend the same Begin stamp by one checked continuously installed
||| transition (foreign, own Retire, or its own still-installed Advance).
public export
0 l3r61AdvanceStamp :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, cut, next, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {prior : Transitions first cut} -> (stamp : L3R60EpisodeOrigin nameEq keyEq actor whole prior) ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  (0 checked : checkedApplyAction @{nameEq} @{keyEq} action cut = Just (tag, next)) ->
  (0 atCut : installedAt @{nameEq} actor cut = True) -> (0 atNext : installedAt @{nameEq} actor next = True) ->
  (advanced : L3R60EpisodeOrigin nameEq keyEq actor whole
     (appendTransitions prior (MoreTransitions (Fired {before = cut} {afterState = next} nameEq keyEq action tag checked) NoTransitions)) **
   locatedActionOrdinal (episodeBegin advanced) = locatedActionOrdinal (episodeBegin stamp))
l3r61AdvanceStamp {nameEq} {keyEq} {actor} {cut} {next} stamp action tag checked atCut atNext =
  (MkL3R60EpisodeOrigin (episodeBegin stamp) (episodeBeginCheck stamp) (episodeBeginEdge stamp)
    (appendTransitions (episodeInside stamp) (MoreTransitions (Fired {before = cut} {afterState = next} nameEq keyEq action tag checked) NoTransitions))
    (appendInstalledTrace (episodeInside stamp) (MoreTransitions (Fired {before = cut} {afterState = next} nameEq keyEq action tag checked) NoTransitions)
      (episodeInsideInstalled stamp) (InstalledStep action tag checked NoTransitions atCut (InstalledEnd atNext)))
    (trans (sym (appendTransitionsAssociative (beforeActionOccurrence (episodeBegin stamp))
      (MoreTransitions (locatedTransition (episodeBegin stamp)) (episodeInside stamp))
      (MoreTransitions (Fired {before = cut} {afterState = next} nameEq keyEq action tag checked) NoTransitions)))
      (cong (\leading => appendTransitions leading (MoreTransitions (Fired {before = cut} {afterState = next} nameEq keyEq action tag checked) NoTransitions))
        (episodePrefixSplit stamp))) ** Refl)

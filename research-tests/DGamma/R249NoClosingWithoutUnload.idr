module DGamma.R249NoClosingWithoutUnload

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| A hypothetical closed episode gives a genuine located Unload request in
||| its global tape. Merely having no ORetire/ORemove would not suffice.
public export
0 r249NoClosingWithoutUnload :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} ->
  {trace : Transitions initial final} ->
  ((actor : name) -> LocatedActionOccurrence (LUnload actor) trace -> Void) ->
  NoClosingEpisodes name key world error value nameEq keyEq trace
r249NoClosingWithoutUnload absent actor episode =
  absent actor (MkLocatedActionOccurrence _ _
    (appendTransitions (prefixThroughOpening episode) (closedInside (locatedEpisode episode)))
    (unloadTransition (closing (locatedEpisode episode))) (traceAfterClosing episode) Refl
    (trans (appendTransitionsAssociative (prefixThroughOpening episode) (closedInside (locatedEpisode episode))
      (MoreTransitions (unloadTransition (closing (locatedEpisode episode))) (traceAfterClosing episode)))
      (trans (appendTransitionsAssociative (traceBeforeOpening episode)
        (MoreTransitions (beginTransition (closedOpening (locatedEpisode episode))) NoTransitions)
        (appendTransitions (closedInside (locatedEpisode episode))
          (MoreTransitions (unloadTransition (closing (locatedEpisode episode))) (traceAfterClosing episode))))
        (trans (cong (\segment => appendTransitions (traceBeforeOpening episode)
          (MoreTransitions (beginTransition (closedOpening (locatedEpisode episode))) segment))
          (sym (appendTransitionsAssociative (closedInside (locatedEpisode episode))
            (MoreTransitions (unloadTransition (closing (locatedEpisode episode))) NoTransitions)
            (traceAfterClosing episode)))) (locatedDecomposition episode)))))

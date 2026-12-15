module DGamma.R251SerialJoin

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R251SerialEpisode
import Decidable.Equality

%default total
%unbound_implicits off

||| Reassociate the actual native tape across one successor step.
public export
0 r251SerialJoin :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {initial, cursor, next, final : SystemState name key value world error} ->
  (leading : Transitions initial cursor) ->
  (episode : R251SerialEpisode name key world error value nameEq keyEq actor cursor) ->
  (gap : Transitions (episodeEndState episode) next) -> (tail : Transitions next final) ->
  appendTransitions (appendTransitions (appendTransitions leading
    (MoreTransitions (beginTransition (episodeBegin episode)) (episodeBody episode))) gap) tail =
  appendTransitions leading (MoreTransitions (beginTransition (episodeBegin episode))
    (appendTransitions (episodeBody episode) (appendTransitions gap tail)))
r251SerialJoin leading episode gap tail =
  trans (appendTransitionsAssociative
    (appendTransitions leading (MoreTransitions (beginTransition (episodeBegin episode)) (episodeBody episode))) gap tail)
    (appendTransitionsAssociative leading
      (MoreTransitions (beginTransition (episodeBegin episode)) (episodeBody episode)) (appendTransitions gap tail))

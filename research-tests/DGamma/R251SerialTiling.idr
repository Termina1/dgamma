module DGamma.R251SerialTiling

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R251SerialEpisode
import Decidable.Equality

%default total
%unbound_implicits off

||| Serial tiling of a native tape after a leading prefix. Each tile owns
||| its edge sequence and the actual dependent gap up to the next cursor.
||| The next prefix is threaded by append, not located retrospectively.
public export
data R251SerialTiling :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (order : List name) ->
  {initial, cursor, final : SystemState name key value world error} ->
  Transitions initial cursor -> Transitions cursor final -> Type where
  R251SerialEnd :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} ->
    {initial, cursor, final : SystemState name key value world error} ->
    {leading : Transitions initial cursor} -> {remaining : Transitions cursor final} ->
    R251SerialTiling nameEq keyEq [] leading remaining
  R251SerialNext :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} -> {order : List name} ->
    {initial, cursor, next, final : SystemState name key value world error} ->
    (leading : Transitions initial cursor) ->
    (episode : R251SerialEpisode name key world error value nameEq keyEq actor cursor) ->
    (gap : Transitions (episodeEndState episode) next) ->
    (tail : Transitions next final) ->
    (0 noEarlier : NoLifecycleBy actor leading) ->
    (0 noLater : NoLifecycleBy actor (appendTransitions gap tail)) ->
    (0 active : supportedActiveAt @{nameEq} actor final = True) ->
    R251SerialTiling nameEq keyEq order
      (appendTransitions (appendTransitions leading
        (MoreTransitions (beginTransition (episodeBegin episode)) (episodeBody episode))) gap) tail ->
    R251SerialTiling nameEq keyEq (actor :: order) leading
      (MoreTransitions (beginTransition (episodeBegin episode))
        (appendTransitions (episodeBody episode) (appendTransitions gap tail)))

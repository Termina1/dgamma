module DGamma.R256InspectBlockRoster

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.R256InspectLegacyBody
import DGamma.R256LegacyObstruction
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Inspect each observed member of the authoritative order. Failure carries
||| the exact member and a forbidden occurrence on that member's own body.
public export
0 r256InspectBlockRoster :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {first, final : SystemState name key value world error} -> {tape : Transitions first final} ->
  (roster : List name) ->
  (observe : (actor : name) -> Elem actor roster -> LocatedOpenEpisodeBlock name key world error value nameEq keyEq actor tape) ->
  Either (actor : name ** member : Elem actor roster ** R256LegacyObstruction (blockBody (observe actor member)))
    ((actor : name) -> (member : Elem actor roster) -> LegacyActorOnly actor (blockBody (observe actor member)))
r256InspectBlockRoster [] observe = Right (\actor, member => void (uninhabited member))
r256InspectBlockRoster {name} (head :: tail) observe =
  case r256InspectLegacyBody (blockActorOnly (observe head Here)) of
    Left blocked => Left (head ** Here ** blocked)
    Right legacy => case r256InspectBlockRoster tail (\actor, member => observe actor (There member)) of
      Left (actor ** member ** blocked) => Left (actor ** There member ** blocked)
      Right rest => Right (supply legacy rest)
  where
    0 supply : LegacyActorOnly head (blockBody (observe head Here)) ->
      ((actor : name) -> (member : Elem actor tail) -> LegacyActorOnly actor (blockBody (observe actor (There member)))) ->
      (actor : name) -> (member : Elem actor (head :: tail)) -> LegacyActorOnly actor (blockBody (observe actor member))
    supply atHead rest _ Here = atHead
    supply atHead rest actor (There member) = rest actor member

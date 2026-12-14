module DGamma.R248CheckLegacyBlocks

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.R224LegacySyntax
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Inspect every authoritative source body needed by the legacy replay.
||| Failure on an attached root or child control is intentional. No caller
||| supplies a legacy proof, a target block, or expanded grammar erasure.
public export
0 r248CheckLegacyBlocks :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {order : List name} ->
  {initial, end : SystemState name key value world error} -> {source : Transitions initial end} ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq order source) ->
  Maybe ((actor : name) -> (member : Elem actor order) -> LegacyActorOnly actor (blockBody (decomposedBlock blocks actor member)))
r248CheckLegacyBlocks {name} {key} {world} {error} {value} {nameEq} {keyEq} {order} {source} blocks =
  inspect order (decomposedBlock blocks)
  where
    0 inspect : (word : List name) ->
      (select : (actor : name) -> Elem actor word -> LocatedOpenEpisodeBlock name key world error value nameEq keyEq actor source) ->
      Maybe ((actor : name) -> (member : Elem actor word) -> LegacyActorOnly actor (blockBody (select actor member)))
    inspect [] select = Just (\actor, member => void (uninhabited member))
    inspect (head :: rest) select = case inspect rest (\actor, member => select actor (There member)) of
      Nothing => Nothing
      Just suffix => classify (legacyBodySyntax (blockActorOnly (select head Here))) Refl suffix
      where
        0 classify : (observed : Bool) -> legacyBodySyntax (blockActorOnly (select head Here)) = observed ->
          ((actor : name) -> (member : Elem actor rest) -> LegacyActorOnly actor (blockBody (select actor (There member)))) ->
          Maybe ((actor : name) -> (member : Elem actor (head :: rest)) -> LegacyActorOnly actor (blockBody (select actor member)))
        classify False marked suffix = Nothing
        classify True marked suffix = Just (supply marked suffix)
          where
            0 supply : legacyBodySyntax (blockActorOnly (select head Here)) = True ->
              ((actor : name) -> (member : Elem actor rest) -> LegacyActorOnly actor (blockBody (select actor (There member)))) ->
              (actor : name) -> (member : Elem actor (head :: rest)) -> LegacyActorOnly actor (blockBody (select actor member))
            supply marked suffix _ Here = legacyBodyFromSyntax (blockActorOnly (select head Here)) marked
            supply marked suffix actor (There member) = suffix actor member

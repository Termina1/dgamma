module DGamma.R253SelectorGuards

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import DGamma.R248CheckLegacyBlocks
import DGamma.R248CheckSwapSafety
import DGamma.R248FindAdjacentOrderSwap
import DGamma.R248SelectLegacyAdjacent
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Factor an observed positive selector result into its exact guard returns.
||| No reduction of the operational result payload is used.
public export
0 r253SelectorGuards :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (before, after : List name) -> {initial, final : SystemState name key value world error} ->
  (source : Transitions initial final) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq before source) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (swap : AdjacentActorOrderSwap name before after) ->
  r248FindAdjacentOrderSwap nameEq before after = Just swap ->
  isJust (r248SelectLegacyAdjacent protocol nameEq keyEq before after source blocks premises unique) = True ->
  ((safe : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises **
    r248CheckSwapSafety nameEq keyEq swap blocks premises = Just safe),
   (legacy : ((actor : name) -> (member : Elem actor before) -> LegacyActorOnly actor
       (blockBody (decomposedBlock blocks actor member))) ** r248CheckLegacyBlocks blocks = Just legacy))
r253SelectorGuards {name} {key} {world} {error} {value} protocol nameEq keyEq before after
    source blocks premises unique swap nominated positive =
  safety (r248CheckSwapSafety nameEq keyEq swap blocks premises) Refl
  where
    0 safety :
      (seen : Maybe (AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises)) ->
      r248CheckSwapSafety nameEq keyEq swap blocks premises = seen ->
      ((safe : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises **
        r248CheckSwapSafety nameEq keyEq swap blocks premises = Just safe),
       (legacy : ((actor : name) -> (member : Elem actor before) -> LegacyActorOnly actor
           (blockBody (decomposedBlock blocks actor member))) ** r248CheckLegacyBlocks blocks = Just legacy))
    safety Nothing rejected = void (uninhabited (trans (sym rejectedQuery) positive))
      where
        0 rejectedQuery : isJust (r248SelectLegacyAdjacent protocol nameEq keyEq before after source blocks premises unique) = False
        rejectedQuery = rewrite nominated in rewrite rejected in Refl
    safety (Just safe) exact = ((safe ** exact), grammar (r248CheckLegacyBlocks blocks) Refl)
      where
        0 grammar :
          (seen : Maybe ((actor : name) -> (member : Elem actor before) -> LegacyActorOnly actor
               (blockBody (decomposedBlock blocks actor member)))) ->
          r248CheckLegacyBlocks blocks = seen ->
          (legacy : ((actor : name) -> (member : Elem actor before) -> LegacyActorOnly actor
               (blockBody (decomposedBlock blocks actor member))) ** r248CheckLegacyBlocks blocks = Just legacy)
        grammar Nothing rejected = void (uninhabited (trans (sym rejectedQuery) positive))
          where
            0 rejectedQuery : isJust (r248SelectLegacyAdjacent protocol nameEq keyEq before after source blocks premises unique) = False
            rejectedQuery = rewrite nominated in rewrite exact in rewrite rejected in Refl
        grammar (Just legacy) accepted = (legacy ** accepted)

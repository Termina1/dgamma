module DGamma.R253SelectorSyntaxRefuses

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
import Decidable.Equality

%default total
%unbound_implicits off

||| A grammar refusal gives an exact Nothing from the original selector,
||| whether it reached the grammar stage or rejected an earlier guard.
public export
0 r253SelectorSyntaxRefuses :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (before, after : List name) -> {initial, final : SystemState name key value world error} ->
  (source : Transitions initial final) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq before source) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  r248CheckLegacyBlocks blocks = Nothing ->
  r248SelectLegacyAdjacent protocol nameEq keyEq before after source blocks premises unique = Nothing
r253SelectorSyntaxRefuses {name} {key} {world} {error} {value}
    protocol nameEq keyEq before after source blocks premises unique rejected =
  nominate (r248FindAdjacentOrderSwap nameEq before after) Refl
  where
    0 nominate : (seen : Maybe (AdjacentActorOrderSwap name before after)) ->
      r248FindAdjacentOrderSwap nameEq before after = seen ->
      r248SelectLegacyAdjacent protocol nameEq keyEq before after source blocks premises unique = Nothing
    nominate Nothing exact = rewrite exact in Refl
    nominate (Just swap) exact = guard (r248CheckSwapSafety nameEq keyEq swap blocks premises) Refl
      where
        0 guard : (seen : Maybe (AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises)) ->
          r248CheckSwapSafety nameEq keyEq swap blocks premises = seen ->
          r248SelectLegacyAdjacent protocol nameEq keyEq before after source blocks premises unique = Nothing
        guard Nothing blocked = rewrite exact in rewrite blocked in Refl
        guard (Just _) passed = rewrite exact in rewrite passed in rewrite rejected in Refl

module DGamma.R256ReadLegacyGuards

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R248CheckSwapSafety
import DGamma.R248FindAdjacentOrderSwap
import DGamma.R248SelectLegacyAdjacent
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| An already successful old selector supplies exact shared nomination and
||| safety observations, not equality of old and new semantic packets.
public export
0 r256ReadLegacyGuards :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (before, after : List name) -> {initial, final : SystemState name key value world error} ->
  (source : Transitions initial final) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq before source) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  isJust (r248SelectLegacyAdjacent protocol nameEq keyEq before after source blocks premises unique) = True ->
  (swap : AdjacentActorOrderSwap name before after **
    safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises **
    (r248FindAdjacentOrderSwap nameEq before after = Just swap,
     r248CheckSwapSafety nameEq keyEq swap blocks premises = Just safety))
r256ReadLegacyGuards {name} {key} {world} {error} {value} protocol nameEq keyEq before after source blocks premises unique succeeded =
  nomination (r248FindAdjacentOrderSwap nameEq before after) Refl
  where
    0 nomination : (seen : Maybe (AdjacentActorOrderSwap name before after)) ->
      r248FindAdjacentOrderSwap nameEq before after = seen ->
      (swap : AdjacentActorOrderSwap name before after **
        safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises **
        (r248FindAdjacentOrderSwap nameEq before after = Just swap,
         r248CheckSwapSafety nameEq keyEq swap blocks premises = Just safety))
    nomination Nothing seen = void (uninhabited (trans (sym no) succeeded))
      where
        0 no : isJust (r248SelectLegacyAdjacent protocol nameEq keyEq before after source blocks premises unique) = False
        no = rewrite seen in Refl
    nomination (Just swap) nominated = safetyResult (r248CheckSwapSafety nameEq keyEq swap blocks premises) Refl
      where
        0 safetyResult : (seen : Maybe (AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises)) ->
          r248CheckSwapSafety nameEq keyEq swap blocks premises = seen ->
          (chosen : AdjacentActorOrderSwap name before after **
            safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq chosen source blocks premises **
            (r248FindAdjacentOrderSwap nameEq before after = Just chosen,
             r248CheckSwapSafety nameEq keyEq chosen blocks premises = Just safety))
        safetyResult Nothing seen = void (uninhabited (trans (sym no) succeeded))
          where
            0 no : isJust (r248SelectLegacyAdjacent protocol nameEq keyEq before after source blocks premises unique) = False
            no = rewrite nominated in rewrite seen in Refl
        safetyResult (Just safe) seen = (swap ** safe ** (nominated, seen))

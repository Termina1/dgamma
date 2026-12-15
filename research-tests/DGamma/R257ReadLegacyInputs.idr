module DGamma.R257ReadLegacyInputs

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R248CheckLegacyBlocks
import DGamma.R248CheckSwapSafety
import DGamma.R248FindAdjacentOrderSwap
import DGamma.R248SelectLegacyAdjacent
import DGamma.R256ReadLegacyGuards
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| On a known old success, read the shared nomination and safety checks,
||| and recover semantic eligibility from that source's old roster check.
||| The old operational result is not returned or equated with anything.
public export
0 r257ReadLegacyInputs :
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
     r248CheckSwapSafety nameEq keyEq swap blocks premises = Just safety,
     (actor : name) -> (member : Elem actor before) -> LegacyActorOnly actor (blockBody (decomposedBlock blocks actor member))))
r257ReadLegacyInputs {name} {key} {world} {error} {value} protocol nameEq keyEq before after source blocks premises unique accepted =
  case r256ReadLegacyGuards protocol nameEq keyEq before after source blocks premises unique accepted of
    (swap ** safety ** (nominated, passed)) =>
      (swap ** safety ** (nominated, passed,
        observe swap safety nominated passed (r248CheckLegacyBlocks blocks) Refl))
  where
    0 observe : (swap : AdjacentActorOrderSwap name before after) ->
      (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises) ->
      r248FindAdjacentOrderSwap nameEq before after = Just swap ->
      r248CheckSwapSafety nameEq keyEq swap blocks premises = Just safety ->
      (seen : Maybe ((actor : name) -> (member : Elem actor before) -> LegacyActorOnly actor (blockBody (decomposedBlock blocks actor member)))) ->
      r248CheckLegacyBlocks blocks = seen ->
      (actor : name) -> (member : Elem actor before) -> LegacyActorOnly actor (blockBody (decomposedBlock blocks actor member))
    observe swap safety nominated passed Nothing exact _ _ = void (uninhabited (trans (sym no) accepted))
      where
        0 no : isJust (r248SelectLegacyAdjacent protocol nameEq keyEq before after source blocks premises unique) = False
        no = rewrite nominated in rewrite passed in rewrite exact in Refl
    observe swap safety nominated passed (Just family) exact actor member = family actor member

module DGamma.R248SelectLegacyAdjacent

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19OperationalAssemblySpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R248FindAdjacentOrderSwap
import DGamma.R248CheckSwapSafety
import DGamma.R248CheckLegacyBlocks
import Decidable.Equality

%default total
%unbound_implicits off

||| Restricted operational selection: find one adjacent transposition,
||| inspect native applicability and the complete legacy source grammar,
||| then actually replay. No target tape, safety, or legacy packet enters.
||| Failure is not a negative result about expanded blocks or many swaps.
public export
0 r248SelectLegacyAdjacent :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (sourceOrder, targetOrder : List name) ->
  {initial, end : SystemState name key value world error} -> (source : Transitions initial end) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  Maybe (swap : AdjacentActorOrderSwap name sourceOrder targetOrder **
    safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises **
    OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq swap source blocks premises safety)
r248SelectLegacyAdjacent protocol nameEq keyEq sourceOrder targetOrder source blocks premises unique =
  case r248FindAdjacentOrderSwap nameEq sourceOrder targetOrder of
    Nothing => Nothing
    Just swap => case r248CheckSwapSafety nameEq keyEq swap blocks premises of
      Nothing => Nothing
      Just safety => case r248CheckLegacyBlocks blocks of
        Nothing => Nothing
        Just legacy => (Just (swap ** safety **
          o19ActualOperationalBlockSwap nameEq keyEq protocol swap source blocks premises safety unique legacy))

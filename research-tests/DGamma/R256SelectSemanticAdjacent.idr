module DGamma.R256SelectSemanticAdjacent

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19OperationalAssemblySpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R248CheckSwapSafety
import DGamma.R248FindAdjacentOrderSwap
import DGamma.R256InspectDecomposition
import DGamma.R256LegacyObstruction
import DGamma.R256SelectionFailure
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Use the genuine order nomination and safety checks, then inspect the
||| actual source roster. No R252 origin, external family, or target tape.
public export
0 r256SelectSemanticAdjacent :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (before, after : List name) ->
  {initial, final : SystemState name key value world error} -> (source : Transitions initial final) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq before source) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  Either (R256SelectionFailure (AdjacentActorOrderSwap name before after)
    (actor : name ** member : Elem actor before ** R256LegacyObstruction (blockBody (decomposedBlock blocks actor member))))
    (swap : AdjacentActorOrderSwap name before after **
     safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises **
     OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq swap source blocks premises safety)
r256SelectSemanticAdjacent protocol nameEq keyEq before after source blocks premises unique =
  case r248FindAdjacentOrderSwap nameEq before after of
    Nothing => Left R256NoAdjacentOrder
    Just swap => case r248CheckSwapSafety nameEq keyEq swap blocks premises of
      Nothing => Left (R256SafetyRefused swap)
      Just safety => case r256InspectDecomposition blocks of
        Left blocked => Left (R256BodyRefused swap blocked)
        Right legacy => Right (swap ** safety **
          o19ActualOperationalBlockSwap nameEq keyEq protocol swap source blocks premises safety unique legacy)

module DGamma.R280OriginalOwnedOperation

import Data.List.Elem
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19SurfaceSpike
import DGamma.R278OwnedOperation
import DGamma.R279BodyOrchestrationAt
import DGamma.R280SelectOriginalColumns

%default total
%unbound_implicits off

||| Produce the constructor-owned operation on the one accepted R277 run.
||| A rejected left cell remains the same authenticated original refusal.
public export
0 r280OriginalOwnedOperation :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {first, sourceLast : SystemState name key value world error} -> (source : Transitions first sourceLast) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks bundle) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  Either
    (a : SystemState name key value world error ** b : SystemState name key value world error ** edge : Transition a b **
     (OccursIn edge (blockBody (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))),
      Not (transitionAction edge = LAdvance (actorLeft swap),
        Either (transitionTag edge = LIterTag) (transitionTag edge = LFinishTag)),
      R279BodyOrchestrationAt (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)) edge))
    (OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq swap source blocks bundle safety)
r280OriginalOwnedOperation nameEq keyEq protocol swap source blocks bundle safety unique =
  r280SelectOriginalColumns nameEq keyEq protocol swap source blocks bundle safety unique
    (\selected, target => r278OwnedOperation nameEq keyEq protocol swap source blocks bundle safety unique {selected} target)

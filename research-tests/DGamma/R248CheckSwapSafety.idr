module DGamma.R248CheckSwapSafety

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.R248SwapOrderWitness
import DGamma.R248CheckNoGeneratedChild
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Independently check the native gap, mutual child-licensing exclusions
||| and real early Begin at the selected source cut. An unsuccessful check
||| does not rule out a different permutation or expanded placement.
public export
0 r248CheckSwapSafety :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {initial, end : SystemState name key value world error} -> {source : Transitions initial end} ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  Maybe (AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises)
r248CheckSwapSafety {name} {key} {world} {error} {value} {protocol} nameEq keyEq swap blocks premises =
  case r248SwapOrderWitness swap of
    (left, right, order) => check left right order (decomposedBlocksFollowOrder blocks _ _ left right order)
  where
    0 check : (left : Elem (actorLeft swap) sourceOrder) -> (right : Elem (actorRight swap) sourceOrder) ->
      (order : BeforeIn (actorLeft swap) (actorRight swap) sourceOrder) ->
      (geometry : BlockBefore name key world error value nameEq keyEq source (actorLeft swap) (actorRight swap)
        (decomposedBlock blocks (actorLeft swap) left) (decomposedBlock blocks (actorRight swap) right)) ->
      Maybe (AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises)
    check left right order geometry = case decEq @{the (DecEq Nat) %search} (transitionCount (betweenBlocks geometry)) Z of
      No gap => Nothing
      Yes adjacent => case r248CheckNoGeneratedChild nameEq (actorRight swap) (blockBody (decomposedBlock blocks (actorLeft swap) left)) of
        Nothing => Nothing
        Just safeLeft => case r248CheckNoGeneratedChild nameEq (actorLeft swap) (blockBody (decomposedBlock blocks (actorRight swap) right)) of
          Nothing => Nothing
          Just safeRight => case checkedEarlyApplicationObserved name key world error value nameEq keyEq
              (blockPreStart (decomposedBlock blocks (actorLeft swap) left)) (LBegin (actorRight swap)) LBeginTag
              (checkedApplyAction @{nameEq} @{keyEq} (LBegin (actorRight swap)) (blockPreStart (decomposedBlock blocks (actorLeft swap) left))) Refl of
            Nothing => Nothing
            Just early => Just (MkAdjacentActorSwapSafety left right order geometry safeLeft safeRight early adjacent)

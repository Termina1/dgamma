module DGamma.R278OwnedDecomposition

import Data.List.Elem
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19CartesianColumnsSpike
import DGamma.CP5O19ExpandedCartesianSpike
import DGamma.CP5O19WholeBlockSpike
import DGamma.CP5O19ReachedBlocksSpike
import DGamma.CP5O19ReachedDecompositionSpike
import DGamma.CP5O19ExpandedAssemblySpike
import DGamma.R277SelectedColumnsCertificate
import DGamma.R278NativeReached
import DGamma.R278OwnedReached

%default total
%unbound_implicits off

||| Construct all nominal decomposition fields on this tape. Keep the
||| constructor-owned selector and order literal; derive disjointness and
||| lifecycle coverage from their physical ranges and the real replay map.
public export
0 r278OwnedDecomposition :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {first, sourceLast : SystemState name key value world error} -> (source : Transitions first sourceLast) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks bundle) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  {selected : R277SelectedColumnsCertificate name key world error value nameEq keyEq protocol swap source blocks bundle safety unique} ->
  (target : R278NativeReached name key world error value nameEq keyEq protocol swap source blocks bundle safety unique selected) ->
  ActorBlockDecomposition name key world error value nameEq keyEq targetOrder (cursorTrace (columnCursor (expandedRun (nativeWhole target))))
r278OwnedDecomposition nameEq keyEq protocol swap source blocks bundle safety unique target =
  MkActorBlockDecomposition
    (o19ActualTargetBlockObligation (r278OwnedReached nameEq keyEq protocol swap source blocks bundle safety unique target))
    (o19ActualTargetBlocksFollowOrderObligation (r278OwnedReached nameEq keyEq protocol swap source blocks bundle safety unique target))
    (\early, late, earlyIn, lateIn, order =>
      o19OrderedBlockRangesDisjoint (cursorTrace (columnCursor (expandedRun (nativeWhole target))))
        (o19ActualTargetBlockObligation (r278OwnedReached nameEq keyEq protocol swap source blocks bundle safety unique target) early earlyIn)
        (o19ActualTargetBlockObligation (r278OwnedReached nameEq keyEq protocol swap source blocks bundle safety unique target) late lateIn)
        (o19ActualTargetBlocksFollowOrderObligation (r278OwnedReached nameEq keyEq protocol swap source blocks bundle safety unique target) early late earlyIn lateIn order))
    (o19ExpandedTargetLifecycleCoverage nameEq keyEq protocol swap source blocks bundle safety unique (nativeWhole target))

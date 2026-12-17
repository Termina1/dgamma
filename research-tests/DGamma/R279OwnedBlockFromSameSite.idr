module DGamma.R279OwnedBlockFromSameSite

import Data.List.Elem
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19ReachedBlocksSpike
import DGamma.CP5O19UntouchedCoreSpike
import DGamma.R277SelectedColumnsCertificate
import DGamma.R278NativeReached
import DGamma.R278TargetSite
import DGamma.R278OwnedMeasuredSite
import DGamma.R278OwnedReached
import DGamma.R278OwnedDecomposition
import DGamma.R278OwnedOperation

%default total
%unbound_implicits off

||| Only the selected blocks are equal. The shape-owned decomposition uses
||| the classified site, so this needs no uniqueness or equality of Elem.
public export
0 r279OwnedBlockFromSameSite :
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
  {owner : name} -> (one, other : Elem owner targetOrder) -> r278TargetSite swap one = r278TargetSite swap other ->
  decomposedBlock (blockSwapBlocks (r278OwnedOperation nameEq keyEq protocol swap source blocks bundle safety unique target)) owner one =
  decomposedBlock (blockSwapBlocks (r278OwnedOperation nameEq keyEq protocol swap source blocks bundle safety unique target)) owner other
r279OwnedBlockFromSameSite nameEq keyEq protocol swap source blocks bundle safety unique target _ _ same =
  cong (\site => measuredBlock (r278OwnedMeasuredSite nameEq keyEq protocol swap source blocks bundle safety unique target site)) same

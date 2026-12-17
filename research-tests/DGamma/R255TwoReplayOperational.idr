module DGamma.R255TwoReplayOperational

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import Decidable.Equality

%default total
%unbound_implicits off

||| Compose two already selected native replays. The second source tape,
||| blocks and invariant bundle are exactly the first result's fields.
public export
0 r255TwoReplayOperational :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {before, middle, after : List name} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {blocks : ActorBlockDecomposition name key world error value nameEq keyEq before source} ->
  {premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source} ->
  {swap : AdjacentActorOrderSwap name before middle} ->
  {safe : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises} ->
  (first : OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq swap source blocks premises safe) ->
  {next : AdjacentActorOrderSwap name middle after} ->
  {nextSafe : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq next
    (blockSwapTrace first) (blockSwapBlocks first) (blockSwapPremises first)} ->
  (second : OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq next
    (blockSwapTrace first) (blockSwapBlocks first) (blockSwapPremises first) nextSafe) ->
  OperationalActorPermutation name key world error value protocol nameEq keyEq
    (ActorPermutationStep swap (ActorPermutationStep next ActorPermutationDone)) source blocks premises (blockSwapTrace second)
r255TwoReplayOperational {blocks} {premises} {swap} {safe} first {next} {nextSafe} second =
  OperationalActorStep swap (ActorPermutationStep next ActorPermutationDone) blocks premises safe first
    (OperationalActorStep next ActorPermutationDone (blockSwapBlocks first) (blockSwapPremises first) nextSafe second
      (OperationalActorDone (blockSwapBlocks second) (blockSwapPremises second)))

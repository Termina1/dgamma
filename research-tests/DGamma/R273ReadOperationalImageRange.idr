module DGamma.R273ReadOperationalImageRange

import Data.List.Elem
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R267MappedCell
import DGamma.R273TestBlockRange

%default total
%unbound_implicits off

||| Test the same physical original image in the actual operational
||| candidate's authoritative block. No containment proof is obtained
||| merely by calling it an image of the earlier source bundle.
public export
0 r273ReadOperationalImageRange : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {sourceOrder, targetOrder : List name} -> {swap : AdjacentActorOrderSwap name sourceOrder targetOrder} ->
  {initial, final, start, end : SystemState name key value world error} -> {source : Transitions initial final} ->
  {blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source} ->
  {premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source} ->
  {safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises} ->
  (step : OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq swap source blocks premises safety) ->
  (owner : name) -> (member : Elem owner targetOrder) ->
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source (blockSwapTrace step)} ->
  {segment : Transitions start end} -> {segmentAt : Nat} -> {request : Action name key value world error} ->
  {local : LocatedActionOccurrence request segment} -> (cell : R267MappedCell chain segmentAt local) ->
  Either (Either (LT (locatedActionOrdinal (mappedHit cell))
                  (transitionCount (traceBeforeBlock (decomposedBlock (blockSwapBlocks step) owner member))))
                 (LTE (transitionCount (traceBeforeBlock (decomposedBlock (blockSwapBlocks step) owner member)) +
                    actorBlockTransitionCount (decomposedBlock (blockSwapBlocks step) owner member))
                    (locatedActionOrdinal (mappedHit cell))))
    (position : Nat ** (LT position (actorBlockTransitionCount (decomposedBlock (blockSwapBlocks step) owner member)),
      transitionCount (traceBeforeBlock (decomposedBlock (blockSwapBlocks step) owner member)) + position = locatedActionOrdinal (mappedHit cell)))
r273ReadOperationalImageRange step owner member cell =
  r273TestBlockRange (decomposedBlock (blockSwapBlocks step) owner member) (locatedActionOrdinal (mappedHit cell))

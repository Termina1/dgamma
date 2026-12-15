module DGamma.R274OperationalRightImageDemand

import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R267MappedCell
import DGamma.R273ReadOperationalImageRange
import DGamma.R274OperationalRightStart
import DGamma.R274WholeRightCoordinate

%default total
%unbound_implicits off

||| Test the actual non-lifecycle image in the authoritative target
||| interval. Geometry removes any left-exterior case and identifies
||| the exact residual demand: this local slot must be below its width.
public export
0 r274OperationalRightImageDemand : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {sourceOrder, targetOrder : List name} -> {swap : AdjacentActorOrderSwap name sourceOrder targetOrder} ->
  {initial, final, start, end : SystemState name key value world error} -> {source : Transitions initial final} ->
  {blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source} ->
  {premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source} ->
  {safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises} ->
  (step : OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq swap source blocks premises safety) ->
  (member : Elem (actorRight swap) targetOrder) ->
  {segment : Transitions start end} -> {segmentAt : Nat} -> {root : name} -> {component : Component key value world error} ->
  {local : LocatedActionOccurrence (OInsert root Root component) segment} ->
  (cell : R267MappedCell (nonEmptyToFiniteAdjacentSwapDerivation (nonEmptyBlockDerivation (blockSwapWholeDerivation step))) segmentAt local) ->
  (slot : Nat) -> LT slot (actorBlockTransitionCount (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))) ->
  segmentAt + locatedActionOrdinal local = transitionCount (traceBeforeBlock (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))) + slot ->
  (transitionCount (traceBeforeBlock (decomposedBlock (blockSwapBlocks step) (actorRight swap) member)) + slot = locatedActionOrdinal (mappedHit cell),
   Dec (LT slot (actorBlockTransitionCount (decomposedBlock (blockSwapBlocks step) (actorRight swap) member))))
r274OperationalRightImageDemand {swap} step member cell slot bound original =
  check (trans (cong (+ slot) (r274OperationalRightStart step member))
    (sym (r274WholeRightCoordinate (blockSwapWholeDerivation step) (mappedHit cell) slot bound (trans (mappedOrigin cell) original))))
  where
    0 reachedBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorRight swap) (blockSwapTrace step)
    reachedBlock = decomposedBlock (blockSwapBlocks step) (actorRight swap) member

    0 check : transitionCount (traceBeforeBlock reachedBlock) + slot = locatedActionOrdinal (mappedHit cell) ->
      (transitionCount (traceBeforeBlock reachedBlock) + slot = locatedActionOrdinal (mappedHit cell),
       Dec (LT slot (actorBlockTransitionCount reachedBlock)))
    check expected = case r273ReadOperationalImageRange step (actorRight swap) member cell of
      Left miss => (expected, No (\inside => contradict expected inside miss))
      Right (position ** (inside, found)) => (expected, Yes (replace {p = \at => LT at (actorBlockTransitionCount reachedBlock)}
        (addLeftInjective (transitionCount (traceBeforeBlock reachedBlock)) position slot (trans found (sym expected))) inside))
      where
        0 contradict : transitionCount (traceBeforeBlock reachedBlock) + slot = locatedActionOrdinal (mappedHit cell) ->
          LT slot (actorBlockTransitionCount reachedBlock) ->
          Either (LT (locatedActionOrdinal (mappedHit cell)) (transitionCount (traceBeforeBlock reachedBlock)))
            (LTE (transitionCount (traceBeforeBlock reachedBlock) + actorBlockTransitionCount reachedBlock) (locatedActionOrdinal (mappedHit cell))) -> Void
        contradict exact inside (Left earlier) = LTImpliesNotGTE earlier
          (replace {p = LTE (transitionCount (traceBeforeBlock reachedBlock))} exact (lteAddRight (transitionCount (traceBeforeBlock reachedBlock))))
        contradict exact inside (Right afterEnd) = LTImpliesNotGTE
          (replace {p = \at => LT at (transitionCount (traceBeforeBlock reachedBlock) + actorBlockTransitionCount reachedBlock)} exact
            (replace {p = \at => LTE at (transitionCount (traceBeforeBlock reachedBlock) + actorBlockTransitionCount reachedBlock)}
              (sym (plusSuccRightSucc (transitionCount (traceBeforeBlock reachedBlock)) slot))
              (plusLteMonotoneLeft (transitionCount (traceBeforeBlock reachedBlock)) (S slot) (actorBlockTransitionCount reachedBlock) inside))) afterEnd

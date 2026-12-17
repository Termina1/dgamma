module DGamma.R275WholeLeftCoordinate

import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R274CountNoTouches
import DGamma.R274CountTouches
import DGamma.R274CrossingBalance
import DGamma.R275LeftTouchWidth

%default total
%unbound_implicits off

||| Read the exact native target ordinal for a source-left occurrence.
||| Every right coordinate crosses it once in the authoritative history;
||| no right-node touch can be that source-left occurrence.
public export
0 r275WholeLeftCoordinate : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {sourceOrder, targetOrder : List name} -> {swap : AdjacentActorOrderSwap name sourceOrder targetOrder} ->
  {initial, final, reached : SystemState name key value world error} ->
  {source : Transitions initial final} -> {target : Transitions initial reached} ->
  {blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source} ->
  {premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source} ->
  {safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises} ->
  (whole : WholeBlockSwapDerivation name key world error value protocol nameEq keyEq swap source blocks premises safety target) ->
  {request : Action name key value world error} -> (hit : LocatedActionOccurrence request target) ->
  (leftPos : Nat) -> LT leftPos (actorBlockTransitionCount (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))) ->
  locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence
    (nonEmptyToFiniteAdjacentSwapDerivation (nonEmptyBlockDerivation whole))) hit) =
    transitionCount (traceBeforeBlock (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))) + leftPos ->
  locatedActionOrdinal hit =
    (transitionCount (traceBeforeBlock (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))) +
     actorBlockTransitionCount (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))) + leftPos
r275WholeLeftCoordinate {swap} {blocks} {safety} whole hit leftPos leftBound original =
  finish (locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence
    (nonEmptyToFiniteAdjacentSwapDerivation (nonEmptyBlockDerivation whole))) hit)) original
    (r274CrossingBalance (blockCrossingLabels whole) (\_, _ => (id, id)) hit)
  where
    0 earlierBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorLeft swap) source
    earlierBlock = decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)

    0 laterBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorRight swap) source
    laterBlock = decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)

    0 finish : (origin : Nat) -> origin = transitionCount (traceBeforeBlock earlierBlock) + leftPos ->
      locatedActionOrdinal hit + r274CountTouches (transitionCount (traceBeforeBlock laterBlock)) snd origin (crossedSourcePositions whole) =
      origin + r274CountTouches (transitionCount (traceBeforeBlock earlierBlock)) fst origin (crossedSourcePositions whole) ->
      locatedActionOrdinal hit = (transitionCount (traceBeforeBlock earlierBlock) + actorBlockTransitionCount laterBlock) + leftPos
    finish origin exact balance =
      trans (sym (plusZeroRightNeutral (locatedActionOrdinal hit)))
        (trans (cong (locatedActionOrdinal hit +)
          (sym (r274CountNoTouches (transitionCount (traceBeforeBlock laterBlock)) snd origin (crossedSourcePositions whole)
            (\(l, r), member, coincidence => selectedLeftRightRangesDisjoint (selectedBlockCoordinateInjectivity safety) leftPos r leftBound
              (snd (everyCrossingUsesSelectedBlocks whole l r member)) (trans (sym exact) coincidence)))))
          (trans balance (trans (cong2 (+) exact (replace {p = \at =>
            r274CountTouches (transitionCount (traceBeforeBlock earlierBlock)) fst at (crossedSourcePositions whole) = actorBlockTransitionCount laterBlock}
            (sym exact) (r275LeftTouchWidth (transitionCount (traceBeforeBlock earlierBlock)) leftPos (actorBlockTransitionCount laterBlock)
              (crossedSourcePositions whole) (blockCrossingPositionsUnique whole)
              (\r, inside => everyBlockPairCrossed whole leftPos r leftBound inside)
              (\r, member => snd (everyCrossingUsesSelectedBlocks whole leftPos r member)))))
            (trans (sym (plusAssociative (transitionCount (traceBeforeBlock earlierBlock)) leftPos (actorBlockTransitionCount laterBlock)))
              (trans (cong (transitionCount (traceBeforeBlock earlierBlock) +) (plusCommutative leftPos (actorBlockTransitionCount laterBlock)))
                (plusAssociative (transitionCount (traceBeforeBlock earlierBlock)) (actorBlockTransitionCount laterBlock) leftPos))))))

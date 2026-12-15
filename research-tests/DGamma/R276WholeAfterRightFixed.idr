module DGamma.R276WholeAfterRightFixed

import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R274CountNoTouches
import DGamma.CP5O19ReachedBlocksSpike
import DGamma.R274CountTouches
import DGamma.R274CrossingBalance

%default total
%unbound_implicits off

||| The sealed map fixes an occurrence whose original cell lies after
||| BOTH selected source blocks. No suffix word or Cartesian schedule
||| is assumed: every recorded native crossing is inside those blocks.
public export
0 r276WholeAfterRightFixed : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {sourceOrder, targetOrder : List name} -> {swap : AdjacentActorOrderSwap name sourceOrder targetOrder} ->
  {initial, final, reached : SystemState name key value world error} ->
  {source : Transitions initial final} -> {target : Transitions initial reached} ->
  {blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source} ->
  {premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source} ->
  {safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises} ->
  (whole : WholeBlockSwapDerivation name key world error value protocol nameEq keyEq swap source blocks premises safety target) ->
  {request : Action name key value world error} -> (hit : LocatedActionOccurrence request target) ->
  LTE (transitionCount (traceBeforeBlock (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))) +
       actorBlockTransitionCount (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)))
      (locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (wholeBlockFiniteDerivation whole)) hit)) ->
  locatedActionOrdinal hit =
    locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (wholeBlockFiniteDerivation whole)) hit)
r276WholeAfterRightFixed {swap} {blocks} {safety} whole hit afterRight =
  trans (sym (plusZeroRightNeutral (locatedActionOrdinal hit)))
    (trans (cong (locatedActionOrdinal hit +) (sym rightZero))
      (trans (r274CrossingBalance (blockCrossingLabels whole) (\_, _ => (id, id)) hit)
        (trans (cong (origin +) leftZero) (plusZeroRightNeutral origin))))
  where
    0 leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorLeft swap) source
    leftBlock = decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)

    0 rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorRight swap) source
    rightBlock = decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)

    0 origin : Nat
    origin = locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (wholeBlockFiniteDerivation whole)) hit)

    0 beforeEnd : (blockStart, width, slot : Nat) -> LT slot width -> LT (blockStart + slot) (blockStart + width)
    beforeEnd blockStart width slot bound = replace {p = \n => LTE n (blockStart + width)}
      (sym (plusSuccRightSucc blockStart slot)) (plusLteMonotoneLeft blockStart (S slot) width bound)

    0 leftBeforeRight : LTE (transitionCount (traceBeforeBlock leftBlock) + actorBlockTransitionCount leftBlock)
      (transitionCount (traceBeforeBlock rightBlock))
    leftBeforeRight = replace {p = \n => LTE n (transitionCount (traceBeforeBlock rightBlock))}
      (o19PrefixThroughCount leftBlock) (o19OrderedBoundaryLTE source leftBlock rightBlock (safetyBlocksOrdered safety))

    0 leftZero : r274CountTouches (transitionCount (traceBeforeBlock leftBlock)) fst origin (crossedSourcePositions whole) = Z
    leftZero = r274CountNoTouches (transitionCount (traceBeforeBlock leftBlock)) fst origin (crossedSourcePositions whole)
      (\(l, r), member, coincidence => LTImpliesNotGTE
        (transitive (beforeEnd (transitionCount (traceBeforeBlock leftBlock)) (actorBlockTransitionCount leftBlock) l
          (fst (everyCrossingUsesSelectedBlocks whole l r member))) (transitive leftBeforeRight
          (transitive (lteAddRight (transitionCount (traceBeforeBlock rightBlock))) afterRight)))
        (replace {p = \n => LTE n (transitionCount (traceBeforeBlock leftBlock) + l)} (sym coincidence) reflexive))

    0 rightZero : r274CountTouches (transitionCount (traceBeforeBlock rightBlock)) snd origin (crossedSourcePositions whole) = Z
    rightZero = r274CountNoTouches (transitionCount (traceBeforeBlock rightBlock)) snd origin (crossedSourcePositions whole)
      (\(l, r), member, coincidence => LTImpliesNotGTE
        (transitive (beforeEnd (transitionCount (traceBeforeBlock rightBlock)) (actorBlockTransitionCount rightBlock) r
          (snd (everyCrossingUsesSelectedBlocks whole l r member))) afterRight)
        (replace {p = \n => LTE n (transitionCount (traceBeforeBlock rightBlock) + r)} (sym coincidence) reflexive))

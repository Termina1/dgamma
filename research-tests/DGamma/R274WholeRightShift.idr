module DGamma.R274WholeRightShift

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
import DGamma.R274RightTouchWidth

%default total
%unbound_implicits off

||| All and only the selected source-left coordinates cross a given
||| source-right occurrence, once each. Its final coordinate is governed
||| by that actual whole history, with no assumption on target grammar.
public export
0 r274WholeRightShift : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {sourceOrder, targetOrder : List name} -> {swap : AdjacentActorOrderSwap name sourceOrder targetOrder} ->
  {initial, final, reached : SystemState name key value world error} ->
  {source : Transitions initial final} -> {target : Transitions initial reached} ->
  {blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source} ->
  {premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source} ->
  {safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises} ->
  (whole : WholeBlockSwapDerivation name key world error value protocol nameEq keyEq swap source blocks premises safety target) ->
  {request : Action name key value world error} -> (hit : LocatedActionOccurrence request target) ->
  (rightPos : Nat) -> LT rightPos (actorBlockTransitionCount (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))) ->
  locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence
    (nonEmptyToFiniteAdjacentSwapDerivation (nonEmptyBlockDerivation whole))) hit) =
    transitionCount (traceBeforeBlock (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))) + rightPos ->
  locatedActionOrdinal hit + actorBlockTransitionCount (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)) =
    transitionCount (traceBeforeBlock (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))) + rightPos
r274WholeRightShift {swap} {blocks} {safety} whole hit rightPos rightBound original =
  finish (locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence
    (nonEmptyToFiniteAdjacentSwapDerivation (nonEmptyBlockDerivation whole))) hit)) original
    (r274CrossingBalance (blockCrossingLabels whole) (\_, _ => (id, id)) hit)
  where
    0 earlierBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorLeft swap) source
    earlierBlock = decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)

    0 laterBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorRight swap) source
    laterBlock = decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)

    0 finish : (origin : Nat) -> origin = transitionCount (traceBeforeBlock laterBlock) + rightPos ->
      locatedActionOrdinal hit + r274CountTouches (transitionCount (traceBeforeBlock laterBlock)) snd origin (crossedSourcePositions whole) =
      origin + r274CountTouches (transitionCount (traceBeforeBlock earlierBlock)) fst origin (crossedSourcePositions whole) ->
      locatedActionOrdinal hit + actorBlockTransitionCount earlierBlock = transitionCount (traceBeforeBlock laterBlock) + rightPos
    finish origin exact balance =
      trans (cong (locatedActionOrdinal hit +) (sym (replace {p = \at =>
        r274CountTouches (transitionCount (traceBeforeBlock laterBlock)) snd at (crossedSourcePositions whole) = actorBlockTransitionCount earlierBlock}
        (sym exact) (r274RightTouchWidth (transitionCount (traceBeforeBlock laterBlock)) rightPos (actorBlockTransitionCount earlierBlock)
          (crossedSourcePositions whole) (blockCrossingPositionsUnique whole)
          (\l, inside => everyBlockPairCrossed whole l rightPos inside rightBound)
          (\l, member => fst (everyCrossingUsesSelectedBlocks whole l rightPos member))))))
        (trans balance (trans (cong (origin +)
          (r274CountNoTouches (transitionCount (traceBeforeBlock earlierBlock)) fst origin (crossedSourcePositions whole)
            (\(l, r), member, coincidence => selectedRightLeftRangesDisjoint (selectedBlockCoordinateInjectivity safety) rightPos l rightBound
              (fst (everyCrossingUsesSelectedBlocks whole l r member)) (trans (sym exact) coincidence))))
          (trans (plusZeroRightNeutral origin) exact)))

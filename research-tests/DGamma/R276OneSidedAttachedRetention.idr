module DGamma.R276OneSidedAttachedRetention

import Data.List
import Data.List.Elem
import Data.Nat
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
import DGamma.CP5O19OneSidedColumnsSpike
import DGamma.CP5O19UntouchedCoreSpike
import DGamma.CP5O19ArbitraryAttachedOrderSpike
import DGamma.R275BlockImageRetention
import DGamma.R276MeasuredPairRetention

%default total
%unbound_implicits off

||| Use a supplied licensed expanded column replay and its OWN measured
||| selected placements (core on the left, single attached root on the right).
||| The Whole constructor exports the run equality; no target choice, block
||| width, suffix cut, or placement oracle is an extra input.
public export
0 r276OneSidedAttachedRetention :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {first, sourceLast : SystemState name key value world error} -> (source : Transitions first sourceLast) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks bundle) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (leftCore : ActorLifecycleCore nameEq (actorLeft swap) (blockBody (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)))) ->
  (attached : O19SelectedAttachedBody name key world error value nameEq (actorRight swap) (actorLeft swap) (blockBody (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)))) ->
  (result : O19ExpandedColumns name key world error value protocol nameEq keyEq source
    (traceBeforeBlock (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)))
    (o19ActionWord (actorBlockTrace (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))))
    (o19ActionWord (actorBlockTrace (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))))
    (o19ActionWord (traceAfterBlock (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))))) ->
  (whole : WholeBlockSwapDerivation name key world error value protocol nameEq keyEq swap source blocks bundle safety (cursorTrace (columnCursor (expandedColumns result))) **
    (R275BlockImageRetention (wholeBlockFiniteDerivation whole) (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))
       (measuredBlock (fst (o19MeasureSelectedAttachedPair nameEq keyEq protocol source (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)) (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)) (safetyBlocksOrdered safety) (safetyBlocksAdjacent safety) bundle unique leftCore attached result))),
     R275BlockImageRetention (wholeBlockFiniteDerivation whole) (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))
       (measuredBlock (snd (o19MeasureSelectedAttachedPair nameEq keyEq protocol source (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)) (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)) (safetyBlocksOrdered safety) (safetyBlocksAdjacent safety) bundle unique leftCore attached result)))))
r276OneSidedAttachedRetention nameEq keyEq protocol swap source blocks bundle safety unique leftCore attached result =
  case o19ObservedColumnsWholeAndRun nameEq keyEq protocol swap source blocks bundle safety unique result of
    (package ** sameRun) => close (replace {p = \run => WholeBlockSwapDerivation name key world error value protocol nameEq keyEq swap source blocks bundle safety (cursorTrace (columnCursor run))}
      sameRun (certifiedWholeBlock (o19ActualWholeBlockObligation package)))
  where
    0 close : (whole : WholeBlockSwapDerivation name key world error value protocol nameEq keyEq swap source blocks bundle safety (cursorTrace (columnCursor (expandedColumns result)))) ->
      (whole : WholeBlockSwapDerivation name key world error value protocol nameEq keyEq swap source blocks bundle safety (cursorTrace (columnCursor (expandedColumns result))) **
        (R275BlockImageRetention (wholeBlockFiniteDerivation whole) (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))
           (measuredBlock (fst (o19MeasureSelectedAttachedPair nameEq keyEq protocol source (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)) (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)) (safetyBlocksOrdered safety) (safetyBlocksAdjacent safety) bundle unique leftCore attached result))),
         R275BlockImageRetention (wholeBlockFiniteDerivation whole) (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))
           (measuredBlock (snd (o19MeasureSelectedAttachedPair nameEq keyEq protocol source (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)) (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)) (safetyBlocksOrdered safety) (safetyBlocksAdjacent safety) bundle unique leftCore attached result)))))
    close whole = (whole ** r276MeasuredPairRetention whole
      (fst (o19MeasureSelectedAttachedPair nameEq keyEq protocol source (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)) (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)) (safetyBlocksOrdered safety) (safetyBlocksAdjacent safety) bundle unique leftCore attached result))
      (snd (o19MeasureSelectedAttachedPair nameEq keyEq protocol source (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)) (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)) (safetyBlocksOrdered safety) (safetyBlocksAdjacent safety) bundle unique leftCore attached result)))

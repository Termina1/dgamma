module DGamma.R276OneSidedAttachedResidue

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
import DGamma.R276MeasuredPairResidue
import DGamma.R276OneSidedAttachedRetention

%default total
%unbound_implicits off

||| Measure the native gap and right exterior on the exact pair licensed
||| by the supplied one-sided run. Neither selected width nor either cut is
||| a hypothesis, and no opaque operational wrapper is identified with it.
public export
0 r276OneSidedAttachedResidue :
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
  (ordered : BlockBefore name key world error value nameEq keyEq (cursorTrace (columnCursor (expandedColumns result))) (actorRight swap) (actorLeft swap)
      (measuredBlock (fst (o19MeasureSelectedAttachedPair nameEq keyEq protocol source (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)) (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)) (safetyBlocksOrdered safety) (safetyBlocksAdjacent safety) bundle unique leftCore attached result))) (measuredBlock (snd (o19MeasureSelectedAttachedPair nameEq keyEq protocol source (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)) (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)) (safetyBlocksOrdered safety) (safetyBlocksAdjacent safety) bundle unique leftCore attached result))) **
    (transitionCount (betweenBlocks ordered) = Z,
     transitionCount (traceAfterBlock (measuredBlock (snd (o19MeasureSelectedAttachedPair nameEq keyEq protocol source (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)) (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)) (safetyBlocksOrdered safety) (safetyBlocksAdjacent safety) bundle unique leftCore attached result)))) = transitionCount (traceAfterBlock (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)))))
r276OneSidedAttachedResidue nameEq keyEq protocol swap source blocks bundle safety unique leftCore attached result =
  case r276OneSidedAttachedRetention nameEq keyEq protocol swap source blocks bundle safety unique leftCore attached result of
    (whole ** _) => r276MeasuredPairResidue whole
      (fst (o19MeasureSelectedAttachedPair nameEq keyEq protocol source (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)) (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)) (safetyBlocksOrdered safety) (safetyBlocksAdjacent safety) bundle unique leftCore attached result))
      (snd (o19MeasureSelectedAttachedPair nameEq keyEq protocol source (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)) (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)) (safetyBlocksOrdered safety) (safetyBlocksAdjacent safety) bundle unique leftCore attached result))

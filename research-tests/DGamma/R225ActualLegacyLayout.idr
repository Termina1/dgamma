module DGamma.R225ActualLegacyLayout

import DGamma.Core
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19CartesianColumnsSpike
import DGamma.CP5O19ActualCartesianSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5O19CartesianLengthSpike
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.CP5O19ReachedBlocksSpike
import DGamma.R222MacroAdjacentLayout
import DGamma.R224LegacyCoordinates
import DGamma.R225ActualLegacySites
import DGamma.R225LegacyLayoutArithmetic
import DGamma.R225LegacyLayoutSelection
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| The original literal trace ends at the SAME state before the moved opening.
export
0 legacyActualMovedPrefix :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {initial, sourceFinal : SystemState name key value world error} -> (source : Transitions initial sourceFinal) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (legacyBlocks : (actor : name) -> (member : Elem actor sourceOrder) ->
    LegacyActorOnly actor (blockBody (decomposedBlock blocks actor member))) ->
  the (cut : SystemState name key value world error ** Transitions initial cut)
    (blockPreStart (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)) ** traceBeforeBlock (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))) =
    (blockPreStart (o19ActualRightLocatedBlock nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks) ** traceBeforeBlock (o19ActualRightLocatedBlock nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks))
legacyActualMovedPrefix {name} {key} {world} {error} {value} nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks =
  samePrefix
    (columnsPrefix (traceBeforeBlock (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)))
      (o19CartesianActualBlocks nameEq keyEq protocol swap source blocks premises safety unique
        (legacyBlocks (actorLeft swap) (safetyLeftInOrder safety)) (legacyBlocks (actorRight swap) (safetyRightInOrder safety))))
    (snd (o19LocatedBlockPrefixes (o19ActualRightLocatedBlock nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks)))
    (sym (fst (o19ActualMovedAbsoluteCounts nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks)))
  where
    0 columnsPrefix : {start, sourceEnd, cut : SystemState name key value world error} ->
      {original : Transitions start sourceEnd} ->
      {leftWord, rightWord, restWord : List (Action name key value world error)} ->
      (front : Transitions start cut) ->
      (run : O19ColumnRun name key world error value protocol nameEq keyEq original front leftWord rightWord restWord) ->
      O19TracePrefix front (cursorTrace (columnCursor run))
    columnsPrefix front run = replace {p = O19TracePrefix front} (columnDecomposition run)
      (o19PrefixAppended front (appendTransitions (columnRight run) (columnRest run)))

    0 samePrefix : {origin, first, second, end : SystemState name key value world error} ->
      {old : Transitions origin first} -> {new : Transitions origin second} -> {whole : Transitions origin end} ->
      O19TracePrefix old whole -> O19TracePrefix new whole -> transitionCount old = transitionCount new ->
      the (cut : SystemState name key value world error ** Transitions origin cut) (first ** old) = (second ** new)
    samePrefix (O19PrefixEmpty _) (O19PrefixEmpty _) exact = Refl
    samePrefix (O19PrefixEmpty _) (O19PrefixMore _ _ _ _) exact = void (uninhabited exact)
    samePrefix (O19PrefixMore _ _ _ _) (O19PrefixEmpty _) exact = void (uninhabited exact)
    samePrefix (O19PrefixMore step _ _ earlier) (O19PrefixMore _ _ _ later) exact =
      cong (\frame => (fst frame ** MoreTransitions step (snd frame)))
        (samePrefix earlier later (successorEqualityInjective exact))

||| Count the exact words of both checked native moved blocks, including
||| the openings, not just the requested sizes.
export
0 legacyActualMovedWidths :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {initial, sourceFinal : SystemState name key value world error} -> (source : Transitions initial sourceFinal) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (legacyBlocks : (actor : name) -> (member : Elem actor sourceOrder) ->
    LegacyActorOnly actor (blockBody (decomposedBlock blocks actor member))) ->
  (actorBlockTransitionCount (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)) = actorBlockTransitionCount (o19ActualLeftLocatedBlock nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks),
   actorBlockTransitionCount (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)) = actorBlockTransitionCount (o19ActualRightLocatedBlock nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks))
legacyActualMovedWidths nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks =
  (trans (sym (o19ActionWordLength (actorBlockTrace (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)))))
      (trans (cong length (sym (snd (snd (snd (o19ActualMovedBoundaryWords nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks))))))
        (o19ActionWordLength (actorBlockTrace (o19ActualLeftLocatedBlock nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks)))),
   trans (sym (o19ActionWordLength (actorBlockTrace (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)))))
      (trans (cong length (sym (fst (snd (snd (o19ActualMovedBoundaryWords nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks))))))
        (o19ActionWordLength (actorBlockTrace (o19ActualRightLocatedBlock nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks)))))

||| The far cut is a measured prefix-through count, then read as
||| the adjacent layout end using native trace append counts.
export
0 legacyActualFarCut :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {initial, sourceFinal : SystemState name key value world error} -> (source : Transitions initial sourceFinal) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (legacyBlocks : (actor : name) -> (member : Elem actor sourceOrder) ->
    LegacyActorOnly actor (blockBody (decomposedBlock blocks actor member))) ->
  (transitionCount (traceBeforeBlock (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))) + actorBlockTransitionCount (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))) =
    (transitionCount (traceBeforeBlock (o19ActualLeftLocatedBlock nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks)) + actorBlockTransitionCount (o19ActualLeftLocatedBlock nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks))
legacyActualFarCut nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks =
  trans (sym (o19PrefixThroughCount (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))))
    (trans (sym (snd (snd (snd (o19ActualMovedAbsoluteCounts nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks))))) (o19PrefixThroughCount (o19ActualLeftLocatedBlock nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks)))

||| Compute the full layout on the two old, actual, located moved windows.
||| All observations belong to the same Cartesian cursor; no assertion of
||| definitional equality to an externally opaque record is used.
export
0 legacyActualCursorLayout :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {initial, sourceFinal : SystemState name key value world error} -> (source : Transitions initial sourceFinal) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (legacyBlocks : (actor : name) -> (member : Elem actor sourceOrder) ->
    LegacyActorOnly actor (blockBody (decomposedBlock blocks actor member))) ->
  MacroAdjacentLayout name key world error value nameEq keyEq
    (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))
    (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))
    (o19ActualRightLocatedBlock nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks)
    (o19ActualLeftLocatedBlock nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks)
    (legacyChainCoordinates (cursorDerivation (columnCursor (o19CartesianActualBlocks nameEq keyEq protocol swap source blocks premises safety unique
      (legacyBlocks (actorLeft swap) (safetyLeftInOrder safety))
      (legacyBlocks (actorRight swap) (safetyRightInOrder safety))))))
legacyActualCursorLayout nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks =
  legacyLayoutFromBackwardBands (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))
    (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))
    (o19ActualRightLocatedBlock nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks)
    (o19ActualLeftLocatedBlock nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks)
    (legacyChainCoordinates (cursorDerivation (columnCursor (o19CartesianActualBlocks nameEq keyEq protocol swap source blocks premises safety unique
      (legacyBlocks (actorLeft swap) (safetyLeftInOrder safety))
      (legacyBlocks (actorRight swap) (safetyRightInOrder safety))))))
    (safetyBlocksOrdered safety) (o19ActualMovedBlocksOrdered nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks)
    (safetyBlocksAdjacent safety) (legacyActualMovedPrefix nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks)
    (fst (legacyActualMovedWidths nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks)) (snd (legacyActualMovedWidths nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks))
    (fst (o19ActualMovedAbsoluteCounts nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks)) (fst (snd (o19ActualMovedAbsoluteCounts nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks)))
    (legacyActualFarCut nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks)
    (sym (o19FiniteTraceCount (cursorDerivation (columnCursor (o19CartesianActualBlocks nameEq keyEq protocol swap source blocks premises safety unique
      (legacyBlocks (actorLeft swap) (safetyLeftInOrder safety)) (legacyBlocks (actorRight swap) (safetyRightInOrder safety)))))))
    (legacyActualCursorCoordinates nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks)

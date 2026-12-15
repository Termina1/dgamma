module DGamma.R276LegacyCursorResidue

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
import DGamma.CP5O19UntouchedCoreSpike
import DGamma.CP5O19WholeBlockSpike
import DGamma.R225ActualLegacyLayout
import DGamma.R276MeasuredPairResidue
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| On the two directly measured legacy Cartesian blocks, build a native
||| order from the measured cuts and read its empty gap and equal suffix
||| counts. This check is on that cursor, not the opaque nominal assembler.
public export
0 r276LegacyCursorResidue :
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
  (ordered : BlockBefore name key world error value nameEq keyEq (cursorTrace (columnCursor (o19CartesianActualBlocks nameEq keyEq protocol swap source blocks premises safety unique (legacyBlocks (actorLeft swap) (safetyLeftInOrder safety)) (legacyBlocks (actorRight swap) (safetyRightInOrder safety))))) (actorRight swap) (actorLeft swap)
      (o19ActualRightLocatedBlock nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks) (o19ActualLeftLocatedBlock nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks) **
    (transitionCount (betweenBlocks ordered) = Z,
     transitionCount (traceAfterBlock (o19ActualLeftLocatedBlock nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks)) = transitionCount (traceAfterBlock (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)))))
r276LegacyCursorResidue nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks =
  case o19ActualMovedAbsoluteCounts nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks of
    (rightStart, (leftStart, _)) => case legacyActualMovedWidths nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks of
      (leftWidth, rightWidth) => r276MeasuredPairResidue (certifiedWholeBlock (o19ActualWholeBlock nameEq keyEq protocol swap source blocks premises safety unique (legacyBlocks (actorLeft swap) (safetyLeftInOrder safety)) (legacyBlocks (actorRight swap) (safetyRightInOrder safety))))
        (MkO19MeasuredBlock (o19ActualRightLocatedBlock nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks) rightStart (sym rightWidth))
        (MkO19MeasuredBlock (o19ActualLeftLocatedBlock nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks) leftStart (sym leftWidth))

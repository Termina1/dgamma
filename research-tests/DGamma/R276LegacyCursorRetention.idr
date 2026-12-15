module DGamma.R276LegacyCursorRetention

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
import DGamma.R275BlockImageRetention
import DGamma.R276MeasuredPairRetention
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| The actual legacy Cartesian Whole retains both located moved blocks.
||| The operands are the very outputs of the old absolute counts and word
||| witnesses. No identity with the opaque whole operational record is used.
public export
0 r276LegacyCursorRetention :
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
  (R275BlockImageRetention (wholeBlockFiniteDerivation (certifiedWholeBlock (o19ActualWholeBlock nameEq keyEq protocol swap source blocks premises safety unique (legacyBlocks (actorLeft swap) (safetyLeftInOrder safety)) (legacyBlocks (actorRight swap) (safetyRightInOrder safety))))) (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)) (o19ActualRightLocatedBlock nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks),
   R275BlockImageRetention (wholeBlockFiniteDerivation (certifiedWholeBlock (o19ActualWholeBlock nameEq keyEq protocol swap source blocks premises safety unique (legacyBlocks (actorLeft swap) (safetyLeftInOrder safety)) (legacyBlocks (actorRight swap) (safetyRightInOrder safety))))) (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)) (o19ActualLeftLocatedBlock nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks))
r276LegacyCursorRetention nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks =
  case o19ActualMovedAbsoluteCounts nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks of
    (rightStart, (leftStart, _)) => case legacyActualMovedWidths nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks of
      (leftWidth, rightWidth) => r276MeasuredPairRetention (certifiedWholeBlock (o19ActualWholeBlock nameEq keyEq protocol swap source blocks premises safety unique (legacyBlocks (actorLeft swap) (safetyLeftInOrder safety)) (legacyBlocks (actorRight swap) (safetyRightInOrder safety))))
        (MkO19MeasuredBlock (o19ActualRightLocatedBlock nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks) rightStart (sym rightWidth))
        (MkO19MeasuredBlock (o19ActualLeftLocatedBlock nameEq keyEq protocol swap source blocks premises safety unique legacyBlocks) leftStart (sym leftWidth))

module DGamma.R277SelectedColumnsCertificate

import Data.List.Elem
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
import DGamma.CP5O19OneSidedColumnsSpike
import DGamma.CP5O19WholeBlockSpike
import DGamma.CP5O19UntouchedCoreSpike
import DGamma.CP5O19ArbitraryAttachedOrderSpike
import DGamma.R275BlockImageRetention

%default total
%unbound_implicits off

||| Successful original-source admission. Placements and the Whole are
||| tied to the exact selected columns, not to the nominal operational API.
public export
record R277SelectedColumnsCertificate
  (name, key, world, error : Type) (value : key -> Type)
  (nameEq : DecEq name) (keyEq : DecEq key) (protocol : RegistrationProtocol key value world error)
  {sourceOrder, targetOrder : List name} (swap : AdjacentActorOrderSwap name sourceOrder targetOrder)
  {first, sourceLast : SystemState name key value world error} (source : Transitions first sourceLast)
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source)
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source)
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks bundle)
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) where
  constructor MkR277SelectedColumnsCertificate
  0 sourcePaperLeft : O19LocalLabels (O19OwnedPaperLabel (actorLeft swap))
    (actorBlockTrace (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)))
  0 sourceLeftCore : ActorLifecycleCore nameEq (actorLeft swap)
    (blockBody (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)))
  0 sourceSelectedRight : O19SelectedAttachedBody name key world error value nameEq (actorRight swap) (actorLeft swap)
    (blockBody (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)))
  0 selectedColumns : O19ExpandedColumns name key world error value protocol nameEq keyEq source
    (traceBeforeBlock (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)))
    (o19ActionWord (actorBlockTrace (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))))
    (o19ActionWord (actorBlockTrace (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))))
    (o19ActionWord (traceAfterBlock (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))))
  0 selectedColumnsExact : selectedColumns = o19OneSidedSelectedColumns nameEq keyEq protocol swap source blocks bundle safety unique sourcePaperLeft sourceSelectedRight
  0 reachedRight : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorRight swap) (cursorTrace (columnCursor (expandedColumns selectedColumns)))
  0 reachedLeft : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorLeft swap) (cursorTrace (columnCursor (expandedColumns selectedColumns)))
  0 selectedRightExact : reachedRight = measuredBlock (fst (o19MeasureSelectedAttachedPair nameEq keyEq protocol source
    (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)) (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))
    (safetyBlocksOrdered safety) (safetyBlocksAdjacent safety) bundle unique sourceLeftCore sourceSelectedRight selectedColumns))
  0 selectedLeftExact : reachedLeft = measuredBlock (snd (o19MeasureSelectedAttachedPair nameEq keyEq protocol source
    (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)) (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))
    (safetyBlocksOrdered safety) (safetyBlocksAdjacent safety) bundle unique sourceLeftCore sourceSelectedRight selectedColumns))
  0 selectedWhole : WholeBlockSwapDerivation name key world error value protocol nameEq keyEq swap source blocks bundle safety
    (cursorTrace (columnCursor (expandedColumns selectedColumns)))
  0 retainsRight : R275BlockImageRetention (wholeBlockFiniteDerivation selectedWhole)
    (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)) reachedRight
  0 retainsLeft : R275BlockImageRetention (wholeBlockFiniteDerivation selectedWhole)
    (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)) reachedLeft
  0 reachedOrder : BlockBefore name key world error value nameEq keyEq (cursorTrace (columnCursor (expandedColumns selectedColumns)))
    (actorRight swap) (actorLeft swap) reachedRight reachedLeft
  0 reachedGapZero : transitionCount (betweenBlocks reachedOrder) = Z
  0 reachedSuffixCount : transitionCount (traceAfterBlock reachedLeft) =
    transitionCount (traceAfterBlock (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)))

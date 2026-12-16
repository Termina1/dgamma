module DGamma.R278NativeReached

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
import DGamma.CP5O19UntouchedCoreSpike
import DGamma.CP5O19WholeBlockSpike
import DGamma.CP5O19ReachedBlocksSpike
import DGamma.CP5O19UntouchedAttachedSpike
import DGamma.R277SelectedColumnsCertificate
import DGamma.R278SelectedSchedule
import DGamma.R278MeasuredSelectionPair

%default total
%unbound_implicits off

||| Native grammar for all target memberships on the accepted source run.
||| Keep the pair given to that producer, its R277 readbacks and the exact
||| native-tail application, for consumers that need more than the tape.
public export
record R278NativeReached
  (name, key, world, error : Type) (value : key -> Type)
  (nameEq : DecEq name) (keyEq : DecEq key) (protocol : RegistrationProtocol key value world error)
  {sourceOrder, targetOrder : List name} (swap : AdjacentActorOrderSwap name sourceOrder targetOrder)
  {first, sourceLast : SystemState name key value world error} (source : Transitions first sourceLast)
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source)
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source)
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks bundle)
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source)
  (selected : R277SelectedColumnsCertificate name key world error value nameEq keyEq protocol swap source blocks bundle safety unique) where
  constructor MkR278NativeReached
  0 nativeWhole : O19WholeBlockUnconditionalObligation name key world error value nameEq keyEq protocol swap source blocks bundle safety unique
  0 nativeRunExact : expandedRun nativeWhole = expandedColumns (selectedColumns selected)
  0 nativeMeasured : R278MeasuredSelectionPair
    (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))
    (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))
    (cursorTrace (columnCursor (expandedRun nativeWhole)))
  0 nativeMeasuredRightExact : measuredBlock (fst nativeMeasured) = replace {p = \run =>
    LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorRight swap) (cursorTrace (columnCursor run))}
    (sym nativeRunExact) (reachedRight selected)
  0 nativeMeasuredLeftExact : measuredBlock (snd nativeMeasured) = replace {p = \run =>
    LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorLeft swap) (cursorTrace (columnCursor run))}
    (sym nativeRunExact) (reachedLeft selected)
  0 nativeReached : O19ReachedUnconditionalObligation name key world error value nameEq keyEq protocol swap source blocks bundle safety unique nativeWhole
  0 nativeReachedExact : nativeReached = o19ReachedFromOneSidedNativeGrammar nameEq keyEq protocol swap source blocks bundle safety unique nativeWhole
    (r278SelectedSchedule nameEq keyEq protocol swap source blocks bundle safety unique selected nativeWhole nativeRunExact) nativeMeasured

module DGamma.L2R79FourthBeginGeometry

import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R6Iteration
import DGamma.Coeffects
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R26WordBirth
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75NativeRequests
import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketRead
import DGamma.L2R76NativeWordFromRequests
import DGamma.L2R77MixedSuffixRequestsSame
import DGamma.L2R77NativeChainHeadWord
import DGamma.L2R78RetainedFinish
import DGamma.L2R79RetainedBeginFinish
import DGamma.L2R79TwoBeginControls
import DGamma.L2R79OneBeginControls

import DGamma.L2R18NativePassage
import DGamma.L2R75MixedPacketTape
import DGamma.L2R77MixedRootEdge
import DGamma.L2R79BeginPairPrefix
import DGamma.L2R79BeginOldSplit
import DGamma.L2R79BeginNewSplit
import DGamma.L2R79BeginContinuationWords

%default total
%unbound_implicits off

||| Actual adjacent Begin/Root at k=2, actual Root/Begin at k=1.
||| The following Finish is part of each literal continuation.
public export
0 fourthBeginGeometry :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  (two : MixedPacketRead actual (FS FZ)) -> (one : MixedPacketRead actual FZ) ->
  (left : RetainedFinish (mixedCoreRest two)) -> (right : RetainedBeginFinish (mixedCoreRest one)) ->
  (old : Transition (segmentState (mixedCut one)) (segmentState (mixedCut two))) ->
  (0 tailLink : segmentRight (mixedCut one) = MoreTransitions old (segmentRight (mixedCut two))) ->
  (0 label : transitionAction old = LBegin 2) ->
  NativeRootPassage Nat Bool Unit String (\_ => Unit) (mixedPacketTape two) (mixedPacketTape one)
fourthBeginGeometry {actual} two one left right old tailLink label =
  MkNativeRootPassage (passageRoot (reachedPassage actual)) (passageComponent (reachedPassage actual)) (LBegin 2)
    (segmentState (mixedCut one)) (segmentState (mixedCut two)) (mixedInserted two) (mixedInserted one) (retainedOpened right)
    (beginPairPrefix actual (mixedCut one)) old (mixedRootEdge two) (mixedRootEdge one)
    (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 2) LBeginTag (retainedBeginCheck right))
    lt rt (nativeTrailOfChain lt) (nativeTrailOfChain rt) label Refl Refl Refl
    (beginOldSplit (mixedCut one) two old tailLink) (beginNewSplit one right)
    (beginContinuationWords two one left right)
  where
    0 lt : Transitions (mixedInserted two) (replayedEnd (mixedSuffix two))
    lt = appendTransitions (replayedTape (mixedCoreRest two)) (replayedTape (mixedSuffix two))

    0 rt : Transitions (retainedOpened right) (replayedEnd (mixedSuffix one))
    rt = MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries)
      (LAdvance 2) LFinishTag (retainedNextCheck right))
      (appendTransitions (retainedControls right) (replayedTape (mixedSuffix one)))

module DGamma.L2R78ThirdFinishGeometry

import Data.DPair
import Data.Fin
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R76NativeResidual
import DGamma.L2R76NativeResidualAppend
import DGamma.L2R76NativePacketRemove
import DGamma.L2R77NativePacketRetire

import DGamma.Coeffects
import DGamma.Effects
import DGamma.L2R2SmallStates
import DGamma.L2R76FourCutRemove
import DGamma.L2R77ThreeCutResidual
import DGamma.L2R77BridgeResiduals

import DGamma.L2R75NativeRequests
import DGamma.L2R77OldRetireBridge
import DGamma.L2R77ThreeCutRequests
import DGamma.L2R77ReadNativeRequestHead

import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketRead
import DGamma.L2R76NativeRequestCount
import DGamma.L2R77NativeWidthTwo

import DGamma.L2R75MixedPacketTape
import DGamma.L2R76RemovePairPrefix
import DGamma.L2R76MixedRemovePairSplit
import DGamma.L2R77RetirePairPrefix
import DGamma.L2R77MixedRootEdge
import DGamma.L2R77RetirePrefixLink

import DGamma.L2R76MixedRemoveRead
import DGamma.L2R77MixedThreeRead
import DGamma.L2R77OldRetireRead
import DGamma.L2R77RetireOldSplit
import DGamma.L2R77RetireNewSplit
import DGamma.L2R77RetireNeighbors

import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R6Iteration
import DGamma.L2R26WordBirth
import DGamma.L2R76NativeWordFromRequests
import DGamma.L2R77MixedSuffixRequestsSame
import DGamma.L2R77NativeChainHeadWord

import DGamma.L2R18NativePassage
import DGamma.L2R77RetireContinuationWord

import DGamma.L2R78FinishNeighbors
import DGamma.L2R78FinishPairPrefix
import DGamma.L2R78FinishContinuationWord

%default total
%unbound_implicits off

||| Genuine R18 geometry for leg three: the exact k=3 Finish then Root
||| becomes the exact k=2 Root then Finish at one retained native prefix.
public export
0 thirdFinishGeometry :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  {three : MixedPacketRead actual (FS (FS FZ))} -> {two : MixedPacketRead actual (FS FZ)} ->
  FinishNeighbors three two -> NativeRootPassage Nat Bool Unit String (\_ => Unit) (mixedPacketTape three) (mixedPacketTape two)
thirdFinishGeometry {actual} {three} {two} neighbors =
  MkNativeRootPassage (passageRoot (reachedPassage actual)) (passageComponent (reachedPassage actual)) (LAdvance 2)
    (segmentState (mixedCut two)) (segmentState (mixedCut three)) (mixedInserted three)
    (mixedInserted two) (rightFinished neighbors) (finishPairPrefix actual (mixedCut two))
    (finishLeft neighbors) (mixedRootEdge three) (mixedRootEdge two) (finishRight neighbors)
    (MoreTransitions (retireLeft neighbors) (MoreTransitions (removeLeft neighbors) (replayedTape (mixedSuffix three))))
    (MoreTransitions (retireRight neighbors) (MoreTransitions (removeRight neighbors) (replayedTape (mixedSuffix two))))
    (nativeTrailOfChain (MoreTransitions (retireLeft neighbors) (MoreTransitions (removeLeft neighbors) (replayedTape (mixedSuffix three)))))
    (nativeTrailOfChain (MoreTransitions (retireRight neighbors) (MoreTransitions (removeRight neighbors) (replayedTape (mixedSuffix two)))))
    (leftFinishLabel neighbors) (rightFinishLabel neighbors) Refl Refl
    (leftFinishSplit neighbors) (rightFinishSplit neighbors) (finishContinuationWord neighbors)

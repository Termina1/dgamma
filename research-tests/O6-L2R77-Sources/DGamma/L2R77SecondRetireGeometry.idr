module DGamma.L2R77SecondRetireGeometry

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

%default total
%unbound_implicits off

||| Genuine R18 geometry for the second leg: k=4 Retire then Root,
||| k=3 Root then Retire. Both post-pair tapes start at actual Removes.
public export
0 secondRetireGeometry : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  {four : MixedPacketRead actual (FS (FS (FS FZ)))} -> {three : MixedPacketRead actual (FS (FS FZ))} ->
  RetireNeighbors four three -> NativeRootPassage Nat Bool Unit String (\_ => Unit) (mixedPacketTape four) (mixedPacketTape three)
secondRetireGeometry {actual} {four} {three} neighbors =
  MkNativeRootPassage (passageRoot (reachedPassage actual)) (passageComponent (reachedPassage actual)) (ORetire 5)
    (segmentState (mixedCut three)) (segmentState (mixedCut four)) (mixedInserted four)
    (mixedInserted three) (reachedRetired neighbors) (retirePairPrefix actual (mixedCut three))
    (oldRetire neighbors) (mixedRootEdge four) (mixedRootEdge three) (newRetire neighbors)
    (MoreTransitions (oldDrop neighbors) (replayedTape (mixedSuffix four)))
    (MoreTransitions (newDrop neighbors) (replayedTape (mixedSuffix three)))
    (nativeTrailOfChain (MoreTransitions (oldDrop neighbors) (replayedTape (mixedSuffix four))))
    (nativeTrailOfChain (MoreTransitions (newDrop neighbors) (replayedTape (mixedSuffix three))))
    (oldRetireAction neighbors) (newRetireAction neighbors) Refl Refl
    (oldNeighborSplit neighbors) (newNeighborSplit neighbors) (retireContinuationWord neighbors)

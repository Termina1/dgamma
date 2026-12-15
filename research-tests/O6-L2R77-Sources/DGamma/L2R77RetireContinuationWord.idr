module DGamma.L2R77RetireContinuationWord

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

%default total
%unbound_implicits off

||| Supplement the exact local splits with a word equality on the two
||| actual continuations. Remove is seen at both physical heads.
export
0 retireContinuationWord : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  {four : MixedPacketRead actual (FS (FS (FS FZ)))} -> {three : MixedPacketRead actual (FS (FS FZ))} ->
  (neighbors : RetireNeighbors four three) ->
  nativeActionWord (nativeTrailOfChain (MoreTransitions (oldDrop neighbors) (replayedTape (mixedSuffix four)))) =
  nativeActionWord (nativeTrailOfChain (MoreTransitions (newDrop neighbors) (replayedTape (mixedSuffix three))))
retireContinuationWord {four} {three} neighbors =
  trans (nativeChainHeadWord (oldDrop neighbors) (replayedTape (mixedSuffix four)))
    (trans (cong2 (::) (trans (oldDropAction neighbors) (sym (newDropAction neighbors))) tailWord)
      (sym (nativeChainHeadWord (newDrop neighbors) (replayedTape (mixedSuffix three)))))
  where
    0 tailWord : nativeActionWord (nativeTrailOfChain (replayedTape (mixedSuffix four))) =
      nativeActionWord (nativeTrailOfChain (replayedTape (mixedSuffix three)))
    tailWord = trans (nativeWordFromRequests (nativeTrailOfChain (replayedTape (mixedSuffix four))))
      (trans (cong (map fst) (mixedSuffixRequestsSame four three))
        (sym (nativeWordFromRequests (nativeTrailOfChain (replayedTape (mixedSuffix three))))))

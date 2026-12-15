module DGamma.L2R78FinishContinuationWord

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

import DGamma.L2R78FinishNeighbors

%default total
%unbound_implicits off

||| Agreement of the full actual post-pair word, including its two
||| physical Retire and Remove heads, before the re-executed suffix.
export
0 finishContinuationWord :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  {three : MixedPacketRead actual (FS (FS FZ))} -> {two : MixedPacketRead actual (FS FZ)} ->
  (neighbors : FinishNeighbors three two) ->
  nativeActionWord (nativeTrailOfChain (MoreTransitions (retireLeft neighbors)
    (MoreTransitions (removeLeft neighbors) (replayedTape (mixedSuffix three))))) =
  nativeActionWord (nativeTrailOfChain (MoreTransitions (retireRight neighbors)
    (MoreTransitions (removeRight neighbors) (replayedTape (mixedSuffix two)))))
finishContinuationWord {three} {two} neighbors =
  trans (nativeChainHeadWord (retireLeft neighbors) (MoreTransitions (removeLeft neighbors) (replayedTape (mixedSuffix three))))
    (trans (cong2 (::) (trans (leftRetireLabel neighbors) (sym (rightRetireLabel neighbors))) removeWord)
      (sym (nativeChainHeadWord (retireRight neighbors) (MoreTransitions (removeRight neighbors) (replayedTape (mixedSuffix two))))))
  where
    0 tailWord : nativeActionWord (nativeTrailOfChain (replayedTape (mixedSuffix three))) =
      nativeActionWord (nativeTrailOfChain (replayedTape (mixedSuffix two)))
    tailWord = trans (nativeWordFromRequests (nativeTrailOfChain (replayedTape (mixedSuffix three))))
      (trans (cong (map fst) (mixedSuffixRequestsSame three two))
        (sym (nativeWordFromRequests (nativeTrailOfChain (replayedTape (mixedSuffix two))))))

    0 removeWord : nativeActionWord (nativeTrailOfChain (MoreTransitions (removeLeft neighbors) (replayedTape (mixedSuffix three)))) =
      nativeActionWord (nativeTrailOfChain (MoreTransitions (removeRight neighbors) (replayedTape (mixedSuffix two))))
    removeWord = trans (nativeChainHeadWord (removeLeft neighbors) (replayedTape (mixedSuffix three)))
      (trans (cong2 (::) (trans (leftRemoveLabel neighbors) (sym (rightRemoveLabel neighbors))) tailWord)
        (sym (nativeChainHeadWord (removeRight neighbors) (replayedTape (mixedSuffix two)))))

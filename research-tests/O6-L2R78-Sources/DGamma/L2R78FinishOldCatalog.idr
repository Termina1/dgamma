module DGamma.L2R78FinishOldCatalog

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
import DGamma.L2R78FinishPairPrefix
import DGamma.L2R77MixedRootEdge
import DGamma.L2R77RetirePrefixLink

import DGamma.L2R76MixedRemoveRead
import DGamma.L2R77MixedThreeRead
import DGamma.L2R77OldRetireRead
import DGamma.L2R77RetireOldSplit
import DGamma.L2R77RetireNewSplit
import DGamma.L2R78FinishNeighbors

import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R6Iteration
import DGamma.L2R26WordBirth
import DGamma.L2R76NativeWordFromRequests
import DGamma.L2R77MixedSuffixRequestsSame
import DGamma.L2R77NativeChainHeadWord

import DGamma.L2R18NativePassage
import DGamma.L2R77RetireContinuationWord

import DGamma.Coeffects
import DGamma.Effects
import DGamma.L2R2SmallStates
import DGamma.L2R5RootCatalog
import DGamma.L2R8NativeWords
import DGamma.L2R75MixedPacketTrail
import DGamma.L2R75MixedRootOccurrence
import DGamma.L2R77CatalogOldCross
import DGamma.L2R77PrefixCatalogExact
import DGamma.L2R78FinishPrefixTrail
import DGamma.L2R78FinishRootSlots
import DGamma.L2R78ThirdFinishGeometry

%default total
%unbound_implicits off

||| The actual k=3 birth at c+3 is exactly the first catalog row after
||| the common count-two trail's catalog. The crossed Finish is silent.
export
0 finishOldCatalog : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  {three : MixedPacketRead actual (FS (FS FZ))} -> {two : MixedPacketRead actual (FS FZ)} ->
  (neighbors : FinishNeighbors three two) ->
  scanRootCatalog 0 (mixedPacketTrail three) =
    scanRootCatalog 0 (finishPrefixTrail actual (mixedCut two)) ++
    MkRootCatalogEntry (locatedActionOrdinal (mixedRootOccurrence three)) (passageRoot (reachedPassage actual)) (passageComponent (reachedPassage actual)) ::
      scanRootCatalog (S (S (transitionCount (finishPairPrefix actual (mixedCut two)))))
        (nativeTrailOfChain (MoreTransitions (retireLeft neighbors) (MoreTransitions (removeLeft neighbors) (replayedTape (mixedSuffix three)))))
finishOldCatalog {actual} {three} {two} neighbors =
  trans (catalogOldCross (fst fixtureDictionaries) (snd fixtureDictionaries)
    (thirdFinishGeometry neighbors) (mixedPacketTrail three) (\_, _ => Refl))
    (cong2 (++) (sym (prefixCatalogExact (finishPrefixTrail actual (mixedCut two))))
      (cong (\at => MkRootCatalogEntry at (passageRoot (reachedPassage actual)) (passageComponent (reachedPassage actual)) ::
        scanRootCatalog (S (S (transitionCount (finishPairPrefix actual (mixedCut two)))))
          (nativeTrailOfChain (MoreTransitions (retireLeft neighbors) (MoreTransitions (removeLeft neighbors) (replayedTape (mixedSuffix three))))))
        (sym (fst (finishRootSlots three two)))))

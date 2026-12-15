module DGamma.L2R78SameFinishRank

import Data.DPair
import Data.Fin
import Data.List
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
import DGamma.L2R78OldFinishRead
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
import DGamma.L2R77RetirePrefixTrail
import DGamma.L2R77RetirePairPrefix
import DGamma.L2R77RetireRootSlots
import DGamma.L2R77SecondRetireGeometry

import DGamma.L2R76RemovePairPrefix
import DGamma.L2R77CatalogAcrossCut
import DGamma.L2R77CatalogNativeHead
import DGamma.L2R78OldFinishRead
import DGamma.L2R77RemovePrefixTrail
import DGamma.L2R78FinishWholePrefixLink

%default total
%unbound_implicits off

||| Stronger than equality of the two rank numbers: extending the actual
||| count-two prefix by the actual Finish leaves its generated catalog
||| unchanged. Thus both neighboring legs select the same catalog rank.
export
0 sameFinishRank : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) ->
  (two : MixedPacketCut actual (FS FZ)) -> (three : MixedPacketCut actual (FS (FS FZ))) ->
  scanRootCatalog 0 (retirePrefixTrail actual three) = scanRootCatalog 0 (finishPrefixTrail actual two)
sameFinishRank actual two three = case oldFinishRead actual two three of
  (edge ** (link, label, _)) =>
    trans (catalogAcrossCut (fst fixtureDictionaries) (snd fixtureDictionaries) (passageComponent (reachedPassage actual))
      (finishPairPrefix actual two) (MoreTransitions edge NoTransitions) (retirePrefixTrail actual three)
      (finishWholePrefixLink two three edge link))
      (trans (cong (scanRootCatalog 0 (nativeTrailOfChain (finishPairPrefix actual two)) ++) (silent edge label))
        (trans (appendNilRightNeutral (scanRootCatalog 0 (nativeTrailOfChain (finishPairPrefix actual two))))
          (sym (prefixCatalogExact (finishPrefixTrail actual two)))))
  where
    0 silent : (edge : Transition (segmentState two) (segmentState three)) -> (0 label : transitionAction edge = LAdvance 2) ->
      scanRootCatalog (transitionCount (finishPairPrefix actual two)) (nativeTrailOfChain (MoreTransitions edge NoTransitions)) = []
    silent edge label = trans (catalogNativeHead edge NoTransitions (transitionCount (finishPairPrefix actual two)))
      (rewrite label in Refl)

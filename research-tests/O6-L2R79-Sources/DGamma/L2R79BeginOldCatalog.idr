module DGamma.L2R79BeginOldCatalog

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

import DGamma.L2R5RootCatalog
import DGamma.L2R75MixedPacketTrail
import DGamma.L2R75MixedRootOccurrence
import DGamma.L2R77CatalogOldCross
import DGamma.L2R77CatalogNewCross
import DGamma.L2R77PrefixCatalogExact
import DGamma.L2R79BeginPrefixTrail
import DGamma.L2R79BeginRootSlots
import DGamma.L2R79FourthBeginGeometry

%default total
%unbound_implicits off

||| The actual k=2 Root birth sits at the join immediately after the
||| count-one prefix catalog. The crossed physical Begin adds no row.
export
0 beginOldCatalog :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  (two : MixedPacketRead actual (FS FZ)) -> (one : MixedPacketRead actual FZ) ->
  (left : RetainedFinish (mixedCoreRest two)) -> (right : RetainedBeginFinish (mixedCoreRest one)) ->
  (old : Transition (segmentState (mixedCut one)) (segmentState (mixedCut two))) ->
  (0 tailLink : segmentRight (mixedCut one) = MoreTransitions old (segmentRight (mixedCut two))) ->
  (0 label : transitionAction old = LBegin 2) ->
  scanRootCatalog 0 (mixedPacketTrail two) =
    scanRootCatalog 0 (beginPrefixTrail actual (mixedCut one)) ++
    MkRootCatalogEntry (locatedActionOrdinal (mixedRootOccurrence two)) (passageRoot (reachedPassage actual)) (passageComponent (reachedPassage actual)) ::
      scanRootCatalog (S (S (transitionCount (beginPairPrefix actual (mixedCut one)))))
        (nativeTrailOfChain (appendTransitions (replayedTape (mixedCoreRest two)) (replayedTape (mixedSuffix two))))
beginOldCatalog {actual} two one left right old tailLink label =
  trans (catalogOldCross (fst fixtureDictionaries) (snd fixtureDictionaries)
    (fourthBeginGeometry two one left right old tailLink label) (mixedPacketTrail two) (\_, _ => Refl))
    (cong2 (++) (sym (prefixCatalogExact (beginPrefixTrail actual (mixedCut one))))
      (cong (\at => MkRootCatalogEntry at (passageRoot (reachedPassage actual)) (passageComponent (reachedPassage actual)) ::
        scanRootCatalog (S (S (transitionCount (beginPairPrefix actual (mixedCut one)))))
          (nativeTrailOfChain (appendTransitions (replayedTape (mixedCoreRest two)) (replayedTape (mixedSuffix two)))))
        (sym (fst (beginRootSlots two one)))))

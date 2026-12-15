module DGamma.L2R79PlaceBeginBirths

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

import Data.List.Elem
import DGamma.L2R23GroupRanks
import DGamma.L2R74NativeJoinMember
import DGamma.L2R79BeginOldCatalog
import DGamma.L2R79BeginNewCatalog
import DGamma.L2R79BeginCatalogPlacement
import DGamma.L2R79SameBeginRank

%default total
%unbound_implicits off

||| Place both actual births after the same ordered count-one catalog.
||| The neighboring third leg's count-two prefix has that catalog too.
export
0 placeBeginBirths :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  (two : MixedPacketRead actual (FS FZ)) -> (one : MixedPacketRead actual FZ) ->
  (left : RetainedFinish (mixedCoreRest two)) -> (right : RetainedBeginFinish (mixedCoreRest one)) ->
  (old : Transition (segmentState (mixedCut one)) (segmentState (mixedCut two))) ->
  (0 tailLink : segmentRight (mixedCut one) = MoreTransitions old (segmentRight (mixedCut two))) ->
  (0 label : transitionAction old = LBegin 2) -> BeginCatalogPlacement two one
placeBeginBirths {actual} two one left right old tailLink label = case beginRootSlots two one of
  (lateSlot, earlySlot) => case nativeJoinMember (mixedPacketTrail two)
    (scanRootCatalog 0 (beginPrefixTrail actual (mixedCut one)))
    (scanRootCatalog (S (S (transitionCount (beginPairPrefix actual (mixedCut one)))))
      (nativeTrailOfChain (appendTransitions (replayedTape (mixedCoreRest two)) (replayedTape (mixedSuffix two)))))
    (MkRootCatalogEntry (locatedActionOrdinal (mixedRootOccurrence two)) (passageRoot (reachedPassage actual)) (passageComponent (reachedPassage actual)))
    (beginOldCatalog two one left right old tailLink label) of
    (oldMember ** oldPrior) => case nativeJoinMember (mixedPacketTrail one)
      (scanRootCatalog 0 (beginPrefixTrail actual (mixedCut one)))
      (scanRootCatalog (S (S (transitionCount (beginPairPrefix actual (mixedCut one)))))
        (nativeTrailOfChain (MoreTransitions (Fired {before = retainedOpened right} {afterState = retainedFinished right}
          (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 2) LFinishTag (retainedNextCheck right))
          (appendTransitions (retainedControls right) (replayedTape (mixedSuffix one))))))
      (MkRootCatalogEntry (locatedActionOrdinal (mixedRootOccurrence one)) (passageRoot (reachedPassage actual)) (passageComponent (reachedPassage actual)))
      (beginNewCatalog two one left right old tailLink label) of
      (newMember ** newPrior) => MkBeginCatalogPlacement lateSlot earlySlot oldMember newMember oldPrior newPrior
        (sameBeginRank actual (mixedCut one) (mixedCut two))

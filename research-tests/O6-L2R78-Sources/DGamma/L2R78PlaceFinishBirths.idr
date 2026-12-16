module DGamma.L2R78PlaceFinishBirths

import Data.DPair
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R2SmallStates
import DGamma.L2R5RootCatalog
import DGamma.L2R6Iteration
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R23GroupRanks
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75NativeRequests
import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketRead
import DGamma.L2R75MixedPacketTape
import DGamma.L2R75MixedPacketTrail
import DGamma.L2R75MixedRootOccurrence
import DGamma.L2R78FinishPairPrefix
import DGamma.L2R78FinishPrefixTrail
import DGamma.L2R26WordBirth
import DGamma.L2R74NativeJoinMember
import DGamma.L2R78FinishNeighbors
import DGamma.L2R78FinishCatalogPlacement
import DGamma.L2R78FinishRootSlots
import DGamma.L2R78FinishOldCatalog
import DGamma.L2R78FinishNewCatalog
import DGamma.L2R78SameFinishRank

%default total
%unbound_implicits off

||| Attach each located Root to its physical join using the separately
||| established exact catalog splits. The genuine extending Finish adds
||| no row, so the prior catalog is also the preceding leg's prior catalog.
export
0 placeFinishBirths :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  {three : MixedPacketRead actual (FS (FS FZ))} -> {two : MixedPacketRead actual (FS FZ)} ->
  FinishNeighbors three two -> FinishCatalogPlacement three two
placeFinishBirths {actual} {three} {two} neighbors = case finishRootSlots three two of
  (lateSlot, earlySlot) => case nativeJoinMember (mixedPacketTrail three)
    (scanRootCatalog 0 (finishPrefixTrail actual (mixedCut two)))
    (scanRootCatalog (S (S (transitionCount (finishPairPrefix actual (mixedCut two)))))
      (nativeTrailOfChain (MoreTransitions (retireLeft neighbors) (MoreTransitions (removeLeft neighbors) (replayedTape (mixedSuffix three))))))
    (MkRootCatalogEntry (locatedActionOrdinal (mixedRootOccurrence three)) (passageRoot (reachedPassage actual)) (passageComponent (reachedPassage actual)))
    (finishOldCatalog neighbors) of
    (oldMember ** oldPrior) => case nativeJoinMember (mixedPacketTrail two)
      (scanRootCatalog 0 (finishPrefixTrail actual (mixedCut two)))
      (scanRootCatalog (S (S (transitionCount (finishPairPrefix actual (mixedCut two)))))
        (nativeTrailOfChain (MoreTransitions (retireRight neighbors) (MoreTransitions (removeRight neighbors) (replayedTape (mixedSuffix two))))))
      (MkRootCatalogEntry (locatedActionOrdinal (mixedRootOccurrence two)) (passageRoot (reachedPassage actual)) (passageComponent (reachedPassage actual)))
      (finishNewCatalog neighbors) of
      (newMember ** newPrior) => MkFinishCatalogPlacement lateSlot earlySlot oldMember newMember oldPrior newPrior
        (sameFinishRank actual (mixedCut two) (mixedCut three))

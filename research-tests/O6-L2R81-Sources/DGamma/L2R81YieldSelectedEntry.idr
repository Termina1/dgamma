module DGamma.L2R81YieldSelectedEntry

import Data.DPair
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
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
import DGamma.L2R75MixedRootSlot
import DGamma.L2R78FirstThreePacketLegs
import DGamma.L2R79BeginPairPrefix
import DGamma.L2R79BeginPrefixTrail
import DGamma.L2R79BeginCatalogPlacement
import DGamma.L2R79FirstFourPacketLegs
import DGamma.L2R80SameYieldPrefixRank
import DGamma.L2R81CatalogTailAtMember

%default total
%unbound_implicits off

||| Reuse the fourth leg's actual early birth membership and earlier
||| catalog. Its retained Child Insert did not add a root-catalog row.
||| No whole paired catalog split or projected moved-birth trial is used.
export
0 yieldSelectedEntry :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> (completed : FirstFourPacketLegs actual) ->
  (after : List (RootCatalogEntry Nat Bool Unit String (\_ => Unit)) **
    scanRootCatalog 0 (mixedPacketTrail (reachedOne completed)) =
      scanRootCatalog 0 (passagePrefixTrail (reachedPassage actual)) ++
      MkRootCatalogEntry (transitionCount (passagePrefix (reachedPassage actual)) + 1)
        (passageRoot (reachedPassage actual)) (passageComponent (reachedPassage actual)) :: after)
yieldSelectedEntry {actual} completed = case catalogTailAtMember
    (MkRootCatalogEntry (locatedActionOrdinal (mixedRootOccurrence (reachedOne completed)))
      (passageRoot (reachedPassage actual)) (passageComponent (reachedPassage actual)))
    (scanRootCatalog 0 (mixedPacketTrail (reachedOne completed))) (earlyBirthMember (beginPhysicalPlacement completed)) of
  (after ** exact) => (after ** trans exact (cong2
    (\prior, ordinal => prior ++ MkRootCatalogEntry ordinal (passageRoot (reachedPassage actual))
      (passageComponent (reachedPassage actual)) :: after)
    (trans (earlyBirthPrior (beginPhysicalPlacement completed)) (sameYieldPrefixRank actual (mixedCut (reachedOne completed))))
    (mixedRootSlot (reachedOne completed))))

module DGamma.L2R81YieldRankDistanceReads

import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R72RestoredPacketTape
import DGamma.L2R72RestoredPacketTrail
import DGamma.L2R74NewCatalogSplit
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75NativeRequests
import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketRead
import DGamma.L2R75MixedPacketTape
import DGamma.L2R75MixedPacketTrail
import DGamma.L2R79FirstFourPacketLegs
import DGamma.L2R81YieldSelectedEntry
import DGamma.L2R81CatalogCoordinateAtRank

%default total
%unbound_implicits off

||| Project just the selected coordinate at the real shared prefix rank.
||| No equality between the two remaining catalogs is asserted.
export
0 yieldRankDistanceReads :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> (completed : FirstFourPacketLegs actual) ->
  (head' (drop (length (scanRootCatalog 0 (passagePrefixTrail (reachedPassage actual))))
    (map (\row => rootDistance (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail (reachedOne completed))
      (catalogOrdinal row)) (scanRootCatalog 0 (mixedPacketTrail (reachedOne completed))))) =
   Just (rootDistance (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail (reachedOne completed))
     (transitionCount (passagePrefix (reachedPassage actual)) + 1)),
   head' (drop (length (scanRootCatalog 0 (passagePrefixTrail (reachedPassage actual))))
    (map (\row => rootDistance (fst fixtureDictionaries) (snd fixtureDictionaries)
      (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) (catalogOrdinal row))
      (scanRootCatalog 0 (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual))))) =
   Just (rootDistance (fst fixtureDictionaries) (snd fixtureDictionaries)
     (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) (transitionCount (passagePrefix (reachedPassage actual)))))
yieldRankDistanceReads {actual} completed = case yieldSelectedEntry completed of
  (later ** exact) =>
    (catalogCoordinateAtRank (\row => rootDistance (fst fixtureDictionaries) (snd fixtureDictionaries)
      (mixedPacketTrail (reachedOne completed)) (catalogOrdinal row)) prior
      (MkRootCatalogEntry (cut + 1) (passageRoot passage) (passageComponent passage)) later
      (scanRootCatalog 0 (mixedPacketTrail (reachedOne completed))) exact,
     catalogCoordinateAtRank (\row => rootDistance (fst fixtureDictionaries) (snd fixtureDictionaries)
      (restoredPacketTrail (oldFamily actual) (newFamily actual) passage) (catalogOrdinal row)) prior
      (MkRootCatalogEntry cut (passageRoot passage) (passageComponent passage))
      (scanRootCatalog (S (cut + 5)) (passageNewSuffixTrail passage))
      (scanRootCatalog 0 (restoredPacketTrail (oldFamily actual) (newFamily actual) passage))
      (newCatalogSplit (oldFamily actual) (newFamily actual) passage))
  where
    0 passage : PacketPassage (oldFamily actual) (newFamily actual) first oldEnd newEnd
    passage = reachedPassage actual

    0 prior : List (RootCatalogEntry Nat Bool Unit String (\_ => Unit))
    prior = scanRootCatalog 0 (passagePrefixTrail passage)

    0 cut : Nat
    cut = transitionCount (passagePrefix passage)

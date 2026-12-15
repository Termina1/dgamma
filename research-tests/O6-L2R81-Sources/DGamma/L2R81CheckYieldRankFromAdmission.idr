module DGamma.L2R81CheckYieldRankFromAdmission

import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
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
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75NativeRequests
import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketRead
import DGamma.L2R75MixedPacketTape
import DGamma.L2R75MixedPacketTrail
import DGamma.L2R75AnchoredPacketMacro
import DGamma.L2R77RankLexRefusal
import DGamma.L2R77RankedNativeLex
import DGamma.L2R79FirstFourPacketLegs
import DGamma.L2R81YieldSelectedDistance
import DGamma.L2R81YieldRankDistanceReads
import DGamma.L2R81SelectedRankRefusal
import DGamma.L2R81ReadRankWithSelectedDistance

%default total
%unbound_implicits off

||| Eliminate the fifth check's selected-distance refusal at the physical
||| rank. The other native checks still run, and the admission and first
||| four linked legs are still necessary inputs to this restricted producer.
export
checkYieldRankFromAdmission :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> (0 admitted : AnchoredPacketMacro actual) -> (completed : FirstFourPacketLegs actual) ->
  Either (Subset RankLexRefusal (\refusal => selectedRankRefusal refusal = False))
    (RankedNativeLex (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail (reachedOne completed))
      (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) root
      (length (scanRootCatalog 0 (passagePrefixTrail (reachedPassage actual)))))
checkYieldRankFromAdmission {root} {actual} admitted completed = readRankWithSelectedDistance (fst fixtureDictionaries) (snd fixtureDictionaries)
  (mixedPacketTrail (reachedOne completed)) (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual))
  root (length (scanRootCatalog 0 (passagePrefixTrail (reachedPassage actual)))) strictRead
  where
    0 rank : Nat
    rank = length (scanRootCatalog 0 (passagePrefixTrail (reachedPassage actual)))

    0 oldRead : RootCatalogEntry Nat Bool Unit String (\_ => Unit) -> Nat
    oldRead row = rootDistance (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail (reachedOne completed)) (catalogOrdinal row)

    0 newRead : RootCatalogEntry Nat Bool Unit String (\_ => Unit) -> Nat
    newRead row = rootDistance (fst fixtureDictionaries) (snd fixtureDictionaries)
      (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) (catalogOrdinal row)

    0 oldCoordinate : Nat
    oldCoordinate = oldRead (MkRootCatalogEntry (transitionCount (passagePrefix (reachedPassage actual)) + 1)
      (passageRoot (reachedPassage actual)) (passageComponent (reachedPassage actual)))

    0 newCoordinate : Nat
    newCoordinate = newRead (MkRootCatalogEntry (transitionCount (passagePrefix (reachedPassage actual)))
      (passageRoot (reachedPassage actual)) (passageComponent (reachedPassage actual)))

    0 strictRead : (new, old : Nat) ->
      (0 atNew : head' (drop rank (map (\row => rootDistance (fst fixtureDictionaries) (snd fixtureDictionaries) (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) (catalogOrdinal row)) (scanRootCatalog 0
        (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual))))) = Just new) ->
      (0 atOld : head' (drop rank (map (\row => rootDistance (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail (reachedOne completed)) (catalogOrdinal row)) (scanRootCatalog 0 (mixedPacketTrail (reachedOne completed))))) = Just old) -> LT new old
    strictRead new old atNew atOld = case yieldRankDistanceReads completed of
      (gotOld, gotNew) => replace {p = \low => LT low old} (justInjective (trans (sym gotNew) atNew))
        (replace {p = LT newCoordinate} (justInjective (trans (sym gotOld) atOld)) (fst (yieldSelectedDistance admitted completed)))

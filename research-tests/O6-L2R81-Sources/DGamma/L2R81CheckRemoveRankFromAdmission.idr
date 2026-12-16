module DGamma.L2R81CheckRemoveRankFromAdmission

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
import DGamma.L2R74QuietExtension
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75NativeRequests
import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketRead
import DGamma.L2R75MixedPacketTape
import DGamma.L2R75MixedPacketTrail
import DGamma.L2R75OriginalMacroTrail
import DGamma.L2R75AnchoredPacketMacro
import DGamma.L2R77RankLexRefusal
import DGamma.L2R77RankedNativeLex
import DGamma.L2R81MixedFourQuietExtension
import DGamma.L2R81SelectedRankRefusal
import DGamma.L2R81ReadRankWithSelectedDistance
import DGamma.L2R81MixedRankDistanceFromRestoration
import DGamma.L2R81OriginalRankDistanceFromRestoration

%default total
%unbound_implicits off

||| First crossing, original k=5 to reached k=4. The selected guard
||| cannot refuse: its two reads are restored distance +5 and +4.
||| No prior k=4 rank success is assumed; whole phaseScanOk is not inferred.
export
checkRemoveRankFromAdmission :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> (0 admitted : AnchoredPacketMacro actual) ->
  (four : MixedPacketRead actual (FS (FS (FS FZ)))) ->
  Either (Subset RankLexRefusal (\refusal => selectedRankRefusal refusal = False))
    (RankedNativeLex (fst fixtureDictionaries) (snd fixtureDictionaries) (originalMacroTrail actual) (mixedPacketTrail four)
      root (length (scanRootCatalog 0 (passagePrefixTrail (reachedPassage actual)))))
checkRemoveRankFromAdmission {root} {actual} admitted four = readRankWithSelectedDistance
  (fst fixtureDictionaries) (snd fixtureDictionaries) (originalMacroTrail actual) (mixedPacketTrail four)
  root (length (scanRootCatalog 0 (passagePrefixTrail (reachedPassage actual)))) strictAt
  where
    0 rank : Nat
    rank = length (scanRootCatalog 0 (passagePrefixTrail (reachedPassage actual)))

    0 baseDistance : Nat
    baseDistance = rootDistance (fst fixtureDictionaries) (snd fixtureDictionaries)
      (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) (transitionCount (passagePrefix (reachedPassage actual)))

    0 strictAt : (newer, older : Nat) ->
      (0 atNew : head' (drop rank (map (\row => rootDistance (fst fixtureDictionaries) (snd fixtureDictionaries)
        (mixedPacketTrail four) (catalogOrdinal row)) (scanRootCatalog 0 (mixedPacketTrail four)))) = Just newer) ->
      (0 atOld : head' (drop rank (map (\row => rootDistance (fst fixtureDictionaries) (snd fixtureDictionaries)
        (originalMacroTrail actual) (catalogOrdinal row)) (scanRootCatalog 0 (originalMacroTrail actual)))) = Just older) -> LT newer older
    strictAt newer older atNew atOld = replace {p = \low => LT low older}
      (justInjective (trans (sym (mixedRankDistanceFromRestoration admitted four (mixedFourQuietExtension four))) atNew))
      (replace {p = LT (baseDistance + 4)}
        (justInjective (trans (sym (originalRankDistanceFromRestoration actual admitted)) atOld))
        (replace {p = LTE (S (baseDistance + 4))} (plusSuccRightSucc baseDistance 4) reflexive))

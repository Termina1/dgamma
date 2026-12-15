module DGamma.L2R81CheckInteriorRankFromAdmission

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
import DGamma.L2R75AnchoredPacketMacro
import DGamma.L2R77RankLexRefusal
import DGamma.L2R77RankedNativeLex
import DGamma.L2R81SelectedRankRefusal
import DGamma.L2R81ReadRankWithSelectedDistance
import DGamma.L2R81MixedRankDistanceFromRestoration

%default total
%unbound_implicits off

||| Adjacent quiet interior reads also have strict selected coordinates
||| at the physical rank. Prior phase/operational work and all other rank
||| guards are outside the conclusion; no prior rank success is assumed.
export
checkInteriorRankFromAdmission :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> {oldSlot, newSlot : Fin 4} -> (0 admitted : AnchoredPacketMacro actual) ->
  (old : MixedPacketRead actual oldSlot) -> (new : MixedPacketRead actual newSlot) ->
  (0 adjacent : finToNat oldSlot = S (finToNat newSlot)) ->
  (0 oldQuiet : QuietExtension (fst fixtureDictionaries) (snd fixtureDictionaries) (passagePrefix (reachedPassage actual)) (mixedPacketTape old)) ->
  (0 newQuiet : QuietExtension (fst fixtureDictionaries) (snd fixtureDictionaries) (passagePrefix (reachedPassage actual)) (mixedPacketTape new)) ->
  Either (Subset RankLexRefusal (\refusal => selectedRankRefusal refusal = False))
    (RankedNativeLex (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail old) (mixedPacketTrail new)
      root (length (scanRootCatalog 0 (passagePrefixTrail (reachedPassage actual)))))
checkInteriorRankFromAdmission {root} {actual} {oldSlot} {newSlot} admitted old new adjacent oldQuiet newQuiet =
  readRankWithSelectedDistance (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail old) (mixedPacketTrail new)
    root (length (scanRootCatalog 0 (passagePrefixTrail (reachedPassage actual)))) strictAt
  where
    0 rank : Nat
    rank = length (scanRootCatalog 0 (passagePrefixTrail (reachedPassage actual)))

    0 baseDistance : Nat
    baseDistance = rootDistance (fst fixtureDictionaries) (snd fixtureDictionaries)
      (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) (transitionCount (passagePrefix (reachedPassage actual)))

    0 strict : LT (baseDistance + S (finToNat newSlot)) (baseDistance + S (finToNat oldSlot))
    strict = replace {p = LTE (S (baseDistance + S (finToNat newSlot)))}
      (trans (plusSuccRightSucc baseDistance (S (finToNat newSlot))) (cong (\off => baseDistance + S off) (sym adjacent))) reflexive

    0 strictAt : (newer, older : Nat) ->
      (0 atNew : head' (drop rank (map (\row => rootDistance (fst fixtureDictionaries) (snd fixtureDictionaries)
        (mixedPacketTrail new) (catalogOrdinal row)) (scanRootCatalog 0 (mixedPacketTrail new)))) = Just newer) ->
      (0 atOld : head' (drop rank (map (\row => rootDistance (fst fixtureDictionaries) (snd fixtureDictionaries)
        (mixedPacketTrail old) (catalogOrdinal row)) (scanRootCatalog 0 (mixedPacketTrail old)))) = Just older) -> LT newer older
    strictAt newer older atNew atOld = replace {p = \low => LT low older}
      (justInjective (trans (sym (mixedRankDistanceFromRestoration admitted new newQuiet)) atNew))
      (replace {p = LT (baseDistance + S (finToNat newSlot))}
        (justInjective (trans (sym (mixedRankDistanceFromRestoration admitted old oldQuiet)) atOld)) strict)

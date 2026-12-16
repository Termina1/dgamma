module DGamma.L2R81YieldReleaseScans

import Data.Fin
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R6ForcedScan
import DGamma.L2R9OrdinalScan
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R72RestoredPacketTape
import DGamma.L2R72RestoredPacketTrail
import DGamma.L2R74QuietExtension
import DGamma.L2R74NewQuietExtension
import DGamma.L2R74QuietPrefixReleaseScan
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75NativeRequests
import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketRead
import DGamma.L2R75MixedPacketTape
import DGamma.L2R75MixedPacketTrail
import DGamma.L2R79RetainedBeginFinish
import DGamma.L2R81MixedYieldQuietExtension
import DGamma.L2R81QuietOmegaPrefixScan

%default total
%unbound_implicits off

||| Both literal tapes compute the same two release scans on only the
||| unchanged prefix, at arbitrary payload, offset, and bounded-scan fuel.
export
0 yieldReleaseScans :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> (one : MixedPacketRead actual FZ) ->
  (recorded : RetainedBeginFinish (mixedCoreRest one)) ->
  (seed : Component Bool (\_ => Unit) Unit String) -> (offset, bound : Nat) ->
  (scanReleaseOrdinals (fst fixtureDictionaries) (snd fixtureDictionaries) seed offset bound (mixedPacketTrail one) =
   scanReleaseOrdinals (fst fixtureDictionaries) (snd fixtureDictionaries) seed offset bound
      (passagePrefixTrail (reachedPassage actual)),
   scanReleaseOrdinals (fst fixtureDictionaries) (snd fixtureDictionaries) seed offset bound
      (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) =
   scanReleaseOrdinals (fst fixtureDictionaries) (snd fixtureDictionaries) seed offset bound
      (passagePrefixTrail (reachedPassage actual)),
   releaseOrdinalScan (fst fixtureDictionaries) (snd fixtureDictionaries) seed (mixedPacketTrail one) =
   releaseOrdinalScan (fst fixtureDictionaries) (snd fixtureDictionaries) seed (passagePrefixTrail (reachedPassage actual)),
   releaseOrdinalScan (fst fixtureDictionaries) (snd fixtureDictionaries) seed
      (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) =
   releaseOrdinalScan (fst fixtureDictionaries) (snd fixtureDictionaries) seed (passagePrefixTrail (reachedPassage actual)))
yieldReleaseScans {actual} one recorded seed offset bound =
  (quietPrefixReleaseScan (mixedYieldQuietExtension one recorded) (passagePrefixTrail (reachedPassage actual))
    (mixedPacketTrail one) seed offset bound,
   quietPrefixReleaseScan (newQuietExtension actual) (passagePrefixTrail (reachedPassage actual))
    (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) seed offset bound,
   quietOmegaPrefixScan (mixedYieldQuietExtension one recorded) (passagePrefixTrail (reachedPassage actual)) (mixedPacketTrail one) seed,
   quietOmegaPrefixScan (newQuietExtension actual) (passagePrefixTrail (reachedPassage actual))
    (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) seed)

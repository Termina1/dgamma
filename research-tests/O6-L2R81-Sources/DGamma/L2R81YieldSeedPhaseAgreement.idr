module DGamma.L2R81YieldSeedPhaseAgreement

import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R10OrdinalData
import DGamma.L2R10PhaseScan
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R72RestoredPacketTape
import DGamma.L2R72RestoredPacketTrail
import DGamma.L2R73AcceptedAnchorSeed
import DGamma.L2R74QuietExtension
import DGamma.L2R74NewQuietExtension
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75NativeRequests
import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketRead
import DGamma.L2R75MixedPacketTape
import DGamma.L2R75MixedPacketTrail
import DGamma.L2R79RetainedBeginFinish
import DGamma.L2R81MixedYieldQuietExtension
import DGamma.L2R81QuietPrefixPhaseRelease
import DGamma.L2R81AcceptedSeedPrefix

%default total
%unbound_implicits off

||| The decoded actor's phaseReleaseCheck at the admitted restoration's
||| seed ordinal is also positive on literal k=1, through their common
||| prefix only. This does not claim another whole phaseScanOk.
export
0 yieldSeedPhaseAgreement :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> (one : MixedPacketRead actual FZ) ->
  (recorded : RetainedBeginFinish (mixedCoreRest one)) -> {entry : RootCatalogEntry Nat Bool Unit String (\_ => Unit)} ->
  (pack : AcceptedAnchorSeed (fst fixtureDictionaries) (snd fixtureDictionaries)
    (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) entry) ->
  (actor : Nat ** (LT (pred (anchorCut pack)) (transitionCount (passagePrefix (reachedPassage actual))),
    phaseReleaseCheck (fst fixtureDictionaries) actor 0 (pred (anchorCut pack)) False
      (phaseEvents (fst fixtureDictionaries) (mixedPacketTrail one)) = True))
yieldSeedPhaseAgreement {actual} one recorded pack = case acceptedSeedPrefix (newQuietExtension actual)
    (passagePrefixTrail (reachedPassage actual)) (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) pack of
  (actor ** (early, accepted)) => (actor ** (early, trans
    (quietPrefixPhaseRelease (mixedYieldQuietExtension one recorded) (passagePrefixTrail (reachedPassage actual))
      (mixedPacketTrail one) actor (pred (anchorCut pack)) early) accepted))

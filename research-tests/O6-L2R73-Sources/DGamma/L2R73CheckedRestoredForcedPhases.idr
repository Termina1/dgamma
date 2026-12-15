module DGamma.L2R73CheckedRestoredForcedPhases

import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R10PhaseScan
import DGamma.L2R12PacketContiguity
import DGamma.L2R5RootCatalog
import DGamma.L2R6ForcedScan
import DGamma.L2R73AcceptedAnchorSeed
import DGamma.L2R73CertifiedSeedPhase
import DGamma.L2R73CheckedForcedSeedPhase
import Data.List.Elem
import DGamma.L2R72RestoredPacketTape
import DGamma.L2R72RestoredPacketTrail
import DGamma.L2R72RestoredPassage

%default total
%unbound_implicits off

||| All forced catalog members of the *actual* R72 restored tape, given
||| its positive whole-tape scanner check. The unrestricted R72 obligation
||| omits that check and is not inhabited here. No endpoint or phase from
||| another tape or a separate later restoration assumption is used.
export
0 checkedRestoredForcedPhases : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) ->
  (0 checked : phaseScanOk (fst fixtureDictionaries) (snd fixtureDictionaries)
    (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) = True) ->
  (entry : RootCatalogEntry Nat Bool Unit String (\_ => Unit)) ->
  (0 member : Elem entry (scanRootCatalog 0 (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)))) ->
  (0 forced : ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries)
    (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) (catalogOrdinal entry)) ->
  (pack : AcceptedAnchorSeed (fst fixtureDictionaries) (snd fixtureDictionaries)
    (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) entry ** CertifiedSeedPhase pack)
checkedRestoredForcedPhases actual checked entry member forced = checkedForcedSeedPhase
  (restoredPacketTape (oldFamily actual) (newFamily actual) (reachedPassage actual))
  (fst fixtureDictionaries) (snd fixtureDictionaries)
  (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) checked entry member forced

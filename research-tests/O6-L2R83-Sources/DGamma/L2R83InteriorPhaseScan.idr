module DGamma.L2R83InteriorPhaseScan

import Data.DPair
import Data.Fin
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R10OrdinalData
import DGamma.L2R10PhaseScan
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
import DGamma.L2R78RetainedFinish
import DGamma.L2R79RetainedBeginFinish
import DGamma.L2R83YieldPhaseScan
import DGamma.L2R83BeginPhaseScan
import DGamma.L2R83FinishPhaseScan
import DGamma.L2R83RetirePhaseScan

%default total
%unbound_implicits off

||| Compose readback transfers from the positive restored scanner to all
||| four supplied actual mixed tapes. Fin 4 selects k=1,2,3,4 in order.
||| No intermediate phase or rank certificate is an input.
export
0 interiorPhaseScan :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  (operational : (slot : Fin 4) -> MixedPacketRead actual slot) ->
  (oneRetained : RetainedBeginFinish (mixedCoreRest (operational FZ))) ->
  (twoRetained : RetainedFinish (mixedCoreRest (operational (FS FZ)))) ->
  (0 restored : phaseScanOk (fst fixtureDictionaries) (snd fixtureDictionaries)
    (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) = True) ->
  (slot : Fin 4) -> phaseScanOk (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail (operational slot)) = True
interiorPhaseScan operational oneRetained twoRetained restored slot = readScan slot
  where
    0 oneCheck : phaseScanOk (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail (operational FZ)) = True
    oneCheck = yieldPhaseScan (operational FZ) oneRetained restored

    0 twoCheck : phaseScanOk (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail (operational (FS FZ))) = True
    twoCheck = beginPhaseScan (operational FZ) (operational (FS FZ)) (operational (FS (FS FZ))) twoRetained oneRetained oneCheck

    0 threeCheck : phaseScanOk (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail (operational (FS (FS FZ)))) = True
    threeCheck = finishPhaseScan (operational (FS FZ)) (operational (FS (FS FZ))) (operational (FS (FS (FS FZ)))) twoRetained twoCheck

    0 readScan : (at : Fin 4) ->
      phaseScanOk (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail (operational at)) = True
    readScan FZ = oneCheck
    readScan (FS FZ) = twoCheck
    readScan (FS (FS FZ)) = threeCheck
    readScan (FS (FS (FS FZ))) = retirePhaseScan (operational (FS (FS FZ))) (operational (FS (FS (FS FZ)))) threeCheck

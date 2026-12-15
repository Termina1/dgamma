module DGamma.L2R83InteriorTapePhases

import Data.DPair
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6ForcedScan
import DGamma.L2R10OrdinalData
import DGamma.L2R10PhaseScan
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R72RestoredPacketTape
import DGamma.L2R72RestoredPacketTrail
import DGamma.L2R73AcceptedAnchorSeed
import DGamma.L2R73CertifiedSeedPhase
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75NativeRequests
import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketRead
import DGamma.L2R75MixedPacketTape
import DGamma.L2R75MixedPacketTrail
import DGamma.L2R75TapePhaseEvidence
import DGamma.L2R75TapePhasesFromCheck
import DGamma.L2R78RetainedFinish
import DGamma.L2R79RetainedBeginFinish
import DGamma.L2R83InteriorPhaseScan

%default total
%unbound_implicits off

||| Seed and certify the R73 family on each actual mixed tape after
||| transferring the restored scanner check. There are no assumed mixed
||| phase families in the operational and retained-replay inputs.
export
0 interiorTapePhases :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  (operational : (slot : Fin 4) -> MixedPacketRead actual slot) ->
  (oneRetained : RetainedBeginFinish (mixedCoreRest (operational FZ))) ->
  (twoRetained : RetainedFinish (mixedCoreRest (operational (FS FZ)))) ->
  (0 restored : phaseScanOk (fst fixtureDictionaries) (snd fixtureDictionaries)
    (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) = True) ->
  (slot : Fin 4) -> TapePhaseEvidence (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail (operational slot))
interiorTapePhases operational oneRetained twoRetained restored slot =
  tapePhasesFromCheck (mixedPacketTape (operational slot))
    (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail (operational slot))
    (interiorPhaseScan operational oneRetained twoRetained restored slot)

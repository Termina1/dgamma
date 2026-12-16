module DGamma.L2R83YieldTapePhases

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
import DGamma.L2R79RetainedBeginFinish
import DGamma.L2R83YieldPhaseScan

%default total
%unbound_implicits off

||| Decode the entire R73 forced-seed family on the actual k=1 tape.
||| The family is decoded anew there, not cast from k=0 or supplied by a
||| previous phase check on k=1. Operational success is still an input.
export
0 yieldTapePhases :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  (one : MixedPacketRead actual FZ) -> (recorded : RetainedBeginFinish (mixedCoreRest one)) ->
  (0 checked : phaseScanOk (fst fixtureDictionaries) (snd fixtureDictionaries)
    (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) = True) ->
  TapePhaseEvidence (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail one)
yieldTapePhases one recorded checked = tapePhasesFromCheck (mixedPacketTape one)
  (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail one) (yieldPhaseScan one recorded checked)

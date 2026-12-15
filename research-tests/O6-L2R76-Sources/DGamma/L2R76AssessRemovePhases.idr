module DGamma.L2R76AssessRemovePhases

import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75CheckedReplay
import DGamma.L2R75NativeRequests
import DGamma.L2R75MixedPacketRead
import DGamma.L2R75MixedPacketTape
import DGamma.L2R76RemovePairPrefix
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R10PhaseScan
import DGamma.L2R75MixedPacketTrail
import DGamma.L2R75OriginalMacroTrail
import DGamma.L2R75TapePhaseEvidence
import Data.List.Elem
import DGamma.L2R5RootCatalog
import DGamma.L2R6ForcedScan
import DGamma.L2R73AcceptedAnchorSeed
import DGamma.L2R73CertifiedSeedPhase
import DGamma.L2R73CheckedForcedSeedPhase

%default total
%unbound_implicits off

||| Check both exact tapes, not the macro endpoint or another slot. A
||| positive pair rebuilds both R73 forced-member families independently.
export
assessRemovePhases : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  (middle : MixedPacketRead actual (FS (FS (FS FZ)))) ->
  Either (Either (Not (phaseScanOk (fst fixtureDictionaries) (snd fixtureDictionaries) (originalMacroTrail actual) = True))
                 (Not (phaseScanOk (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail middle) = True)))
    (TapePhaseEvidence (fst fixtureDictionaries) (snd fixtureDictionaries) (originalMacroTrail actual),
     TapePhaseEvidence (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail middle))
assessRemovePhases {run} {actual} middle =
  case (decEq @{the (DecEq Bool) %search} (phaseScanOk (fst fixtureDictionaries) (snd fixtureDictionaries) (originalMacroTrail actual)) True,
        decEq @{the (DecEq Bool) %search} (phaseScanOk (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail middle)) True) of
    (No oldRefused, _) => Left (Left oldRefused)
    (Yes _, No newRefused) => Left (Right newRefused)
    (Yes oldChecked, Yes newChecked) => Right
      (MkTapePhaseEvidence oldChecked (\entry, member, forced => checkedForcedSeedPhase run
        (fst fixtureDictionaries) (snd fixtureDictionaries) (originalMacroTrail actual) oldChecked entry member forced),
       MkTapePhaseEvidence newChecked (\entry, member, forced => checkedForcedSeedPhase (mixedPacketTape middle)
        (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail middle) newChecked entry member forced))

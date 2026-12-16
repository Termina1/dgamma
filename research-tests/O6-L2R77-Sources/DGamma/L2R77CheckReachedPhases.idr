module DGamma.L2R77CheckReachedPhases

import Data.Fin
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75NativeRequests
import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketRead
import DGamma.L2R75MixedPacketTape
import DGamma.L2R10PhaseScan
import DGamma.L2R75MixedPacketTrail
import DGamma.L2R75TapePhaseEvidence
import Data.DPair
import Data.List.Elem
import DGamma.L2R5RootCatalog
import DGamma.L2R6ForcedScan
import DGamma.L2R73AcceptedAnchorSeed
import DGamma.L2R73CertifiedSeedPhase
import DGamma.L2R73CheckedForcedSeedPhase
import DGamma.L2R75MixedPacketRefusal
import DGamma.L2R75TryMixedPacket
import DGamma.L2R75CheckedMixedPacket

%default total
%unbound_implicits off

||| Fresh phase observation of this exact successful mixed tape. Do not
||| borrow a check at another slot or reproduce the operational replay.
export
checkReachedPhases : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> {slot : Fin 4} -> (middle : MixedPacketRead actual slot) ->
  Either (Not (phaseScanOk (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail middle) = True))
    (TapePhaseEvidence (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail middle))
checkReachedPhases middle = case decEq @{the (DecEq Bool) %search}
  (phaseScanOk (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail middle)) True of
  No refused => Left refused
  Yes checked => Right (MkTapePhaseEvidence checked (\entry, member, forced =>
    checkedForcedSeedPhase (mixedPacketTape middle) (fst fixtureDictionaries) (snd fixtureDictionaries)
      (mixedPacketTrail middle) checked entry member forced))

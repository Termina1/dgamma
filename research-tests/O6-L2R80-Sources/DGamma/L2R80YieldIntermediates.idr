module DGamma.L2R80YieldIntermediates

import Data.Fin
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R2SmallStates
import DGamma.L2R8NativeWords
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
import DGamma.L2R75MixedPacketTrail
import DGamma.L2R75CheckedMixedPacket
import DGamma.L2R75TapePhaseEvidence
import DGamma.L2R77FirstTwoPacketLegs
import DGamma.L2R78FirstThreePacketLegs
import DGamma.L2R79FirstFourPacketLegs

%default total
%unbound_implicits off

||| Fin 4 indexes the exact four accepted middle tapes, in order k=1..4.
||| Preserve each phase family on the same tape used by both adjacent legs.
public export
yieldIntermediates :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> (legs : FirstFourPacketLegs actual) ->
  (slot : Fin 4) -> CheckedMixedPacket actual slot
yieldIntermediates legs FZ = MkCheckedMixedPacket (reachedOne legs) (onePhase legs)
yieldIntermediates legs (FS FZ) = MkCheckedMixedPacket (reachedTwo (firstThreeLegs legs)) (twoPhase (firstThreeLegs legs))
yieldIntermediates legs (FS (FS FZ)) = MkCheckedMixedPacket
  (reachedThree (firstTwoLegs (firstThreeLegs legs))) (threePhase (firstTwoLegs (firstThreeLegs legs)))
yieldIntermediates legs (FS (FS (FS FZ))) = MkCheckedMixedPacket
  (reachedFour (firstTwoLegs (firstThreeLegs legs))) (fourPhase (firstTwoLegs (firstThreeLegs legs)))

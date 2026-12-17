module DGamma.L2R75AssessMixedPacket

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
import DGamma.L2R75TapePhasesFromCheck
import DGamma.L2R75MixedPacketRefusal
import DGamma.L2R75TryMixedPacket
import DGamma.L2R75CheckedMixedPacket

%default total
%unbound_implicits off

||| `Left` is an operational replay refusal. The inner `Left` is distinct:
||| a genuinely reached mixed tape whose own whole scanner is negative.
||| The positive path consumes only a fresh check on that same mixed tape.
export
assessMixedPacket :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) -> (slot : Fin 4) ->
  Either (MixedPacketRefusal actual slot)
    (Either (middle : MixedPacketRead actual slot **
      Not (phaseScanOk (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail middle) = True))
      (CheckedMixedPacket actual slot))
assessMixedPacket actual slot = case tryMixedPacket actual slot of
  Left refused => Left refused
  Right middle => case decEq @{the (DecEq Bool) %search}
    (phaseScanOk (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail middle)) True of
      No refused => Right (Left (middle ** refused))
      Yes checked => Right (Right (MkCheckedMixedPacket middle
        (tapePhasesFromCheck (mixedPacketTape middle) (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail middle) checked)))

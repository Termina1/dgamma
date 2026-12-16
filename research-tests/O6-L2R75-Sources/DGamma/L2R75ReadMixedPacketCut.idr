module DGamma.L2R75ReadMixedPacketCut

import Data.Fin
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import Data.Nat
import DGamma.L2R75SplitNativeSegment

%default total
%unbound_implicits off

||| Source and both trails are read from the exact old packet. Finite
||| interior offsets and the actual count-five proof rule out overrun.
export
readMixedPacketCut :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) -> (slot : Fin 4) -> MixedPacketCut actual slot
readMixedPacketCut actual slot = splitNativeSegment (assembledTrace assembled) (assembledTrail assembled)
  (S (finToNat slot)) (replace {p = LTE (S (finToNat slot))} (sym (assembledCount assembled)) (within slot))
  where
    assembled : CoreNativeRun (oldFamily actual)
    assembled = assembleCoreNative (oldFamily actual) (passageOldPacket (reachedPassage actual))

    0 within : (i : Fin 4) -> LTE (S (finToNat i)) 5
    within FZ = LTESucc LTEZero
    within (FS FZ) = LTESucc (LTESucc LTEZero)
    within (FS (FS FZ)) = LTESucc (LTESucc (LTESucc LTEZero))
    within (FS (FS (FS FZ))) = LTESucc (LTESucc (LTESucc (LTESucc LTEZero)))

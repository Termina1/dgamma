module DGamma.L2R75MixedPacketCut

import Data.Fin
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut

%default total
%unbound_implicits off

||| Fin 4 enumerates the interior packet cuts 1,2,3,4 (not its endpoints).
||| Every cut refers to the first, literal original core, not a prior replay.
public export
MixedPacketCut :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  RestoredPassage run root comp newEnd -> Fin 4 -> Type
MixedPacketCut actual slot = NativeSegmentCut
  (assembledTrace (assembleCoreNative (oldFamily actual) (passageOldPacket (reachedPassage actual)))) (S (finToNat slot))

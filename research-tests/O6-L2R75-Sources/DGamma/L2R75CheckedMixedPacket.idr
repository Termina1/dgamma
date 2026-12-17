module DGamma.L2R75CheckedMixedPacket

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

%default total
%unbound_implicits off

||| This slot's complete mixed tape was checked, with its own restricted
||| R73 phase family. The opposite endpoint's check cannot fill this field.
public export
record CheckedMixedPacket
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String}
  {run : Transitions first oldEnd} {root : Nat} {comp : Component Bool (\_ => Unit) Unit String}
  (actual : RestoredPassage run root comp newEnd) (slot : Fin 4) where
  constructor MkCheckedMixedPacket
  interiorRead : MixedPacketRead actual slot
  0 interiorPhases : TapePhaseEvidence (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail interiorRead)

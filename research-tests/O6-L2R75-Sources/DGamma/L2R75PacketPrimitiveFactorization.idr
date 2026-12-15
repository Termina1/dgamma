module DGamma.L2R75PacketPrimitiveFactorization

import Data.Fin
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R72RestoredPassage
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R10PhaseScan
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75NativeRequests
import DGamma.L2R75MixedPacketRead
import DGamma.L2R75MixedPacketTape
import DGamma.L2R75MixedPacketTrail
import DGamma.L2R75CheckedMixedPacket
import DGamma.L2R75AnchoredPacketMacro
import DGamma.L2R72RestoredPacketTape
import DGamma.L2R72RestoredPacketTrail
import DGamma.L2R75OriginalMacroTrail
import DGamma.L2R75PrimitivePacketLeg

%default total
%unbound_implicits off

||| This is the restricted research factorization target, not a component
||| of `PacketMacroMove`. There must be four independently checked middle
||| tapes. Each is used literally on both neighboring legs. The five legs
||| pass the selected Root leftwards across Remove, Retire, Finish, Begin,
||| and Child Insert at cuts c+4 through c. No instance is built here.
public export
record PacketPrimitiveFactorization
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String}
  {run : Transitions first oldEnd} {root : Nat} {comp : Component Bool (\_ => Unit) Unit String}
  (actual : RestoredPassage run root comp newEnd) (admitted : AnchoredPacketMacro actual) where
  constructor MkPacketPrimitiveFactorization
  intermediates : (slot : Fin 4) -> CheckedMixedPacket actual slot
  0 acrossRemove : PrimitivePacketLeg (originalMacroTrail actual)
    (mixedPacketTrail (interiorRead (intermediates (FS (FS (FS FZ)))))) root comp (ORemove 5)
    (transitionCount (passagePrefix (reachedPassage actual)) + 4)
  0 acrossRetire : PrimitivePacketLeg (mixedPacketTrail (interiorRead (intermediates (FS (FS (FS FZ))))))
    (mixedPacketTrail (interiorRead (intermediates (FS (FS FZ))))) root comp (ORetire 5)
    (transitionCount (passagePrefix (reachedPassage actual)) + 3)
  0 acrossFinish : PrimitivePacketLeg (mixedPacketTrail (interiorRead (intermediates (FS (FS FZ)))))
    (mixedPacketTrail (interiorRead (intermediates (FS FZ)))) root comp (LAdvance 2)
    (transitionCount (passagePrefix (reachedPassage actual)) + 2)
  0 acrossBegin : PrimitivePacketLeg (mixedPacketTrail (interiorRead (intermediates (FS FZ))))
    (mixedPacketTrail (interiorRead (intermediates FZ))) root comp (LBegin 2)
    (transitionCount (passagePrefix (reachedPassage actual)) + 1)
  0 acrossYield : PrimitivePacketLeg (mixedPacketTrail (interiorRead (intermediates FZ)))
    (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) root comp
    (OInsert 5 (ChildOf 2) (smallComponent False)) (transitionCount (passagePrefix (reachedPassage actual)))

module DGamma.L2R75PacketMacroMove

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R6Iteration
import DGamma.L2R8CoreContract
import DGamma.L2R10OrdinalData
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPacketTape
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativePacketExchange
import DGamma.L2R5Extensional
import DGamma.L2R75OldPacketRoot
import DGamma.L2R75NewPacketRoot
import DGamma.L2R75OldLocatedCore
import DGamma.L2R75NewLocatedCore

%default total
%unbound_implicits off

||| Geometry, exact physical readback, whole external orchestration and
||| endpoint transport are independent of scanner admissibility. All are
||| tied to the same R72 run and its actual restored tape.
public export
record PacketMacroMove
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String}
  {run : Transitions first oldEnd} {root : Nat} {comp : Component Bool (\_ => Unit) Unit String}
  (actual : RestoredPassage run root comp newEnd) where
  constructor MkPacketMacroMove
  0 macroExchange : NativePacketExchange run
    (restoredPacketTape (oldFamily actual) (newFamily actual) (reachedPassage actual)) root comp
  0 macroBirthSlots :
    (locatedActionOrdinal (oldPacketRoot actual) = transitionCount (passagePrefix (reachedPassage actual)) + 5,
     locatedActionOrdinal (newPacketRoot actual) = transitionCount (passagePrefix (reachedPassage actual)))
  0 macroCoreSlots :
    (nativeActionWord (coreTrail (newLocatedCore actual)) = nativeActionWord (coreTrail (oldLocatedCore actual)),
     transitionCount (nativeCore (oldLocatedCore actual)) = 5,
     transitionCount (nativeCore (newLocatedCore actual)) = 5,
     transitionCount (beforeCore (oldLocatedCore actual)) = transitionCount (passagePrefix (reachedPassage actual)),
     transitionCount (beforeCore (newLocatedCore actual)) = S (transitionCount (passagePrefix (reachedPassage actual))))
  0 macroExternal : SameExternalOrchestration (fst fixtureDictionaries) run
    (restoredPacketTape (oldFamily actual) (newFamily actual) (reachedPassage actual))
  0 macroEndpoint : RegistryExtensional Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) oldEnd newEnd

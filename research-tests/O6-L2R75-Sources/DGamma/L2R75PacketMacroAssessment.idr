module DGamma.L2R75PacketMacroAssessment

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R6Anchors
import DGamma.L2R10OrdinalData
import DGamma.L2R10PhaseScan
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPacketTape
import DGamma.L2R72RestoredPacketTrail
import DGamma.L2R72RestoredPassage
import DGamma.L2R75OriginalMacroTrail
import DGamma.L2R75AnchoredPacketMacro

%default total
%unbound_implicits off

||| Neither a failed scanner nor an absent anchor invalidates the two
||| checked native tapes. Each refusal is local to this exact interface.
public export
record PacketMacroAssessment
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String}
  {run : Transitions first oldEnd} {root : Nat} {comp : Component Bool (\_ => Unit) Unit String}
  (actual : RestoredPassage run root comp newEnd) where
  constructor MkPacketMacroAssessment
  scannedMacro : Either
    (Not (phaseScanOk (fst fixtureDictionaries) (snd fixtureDictionaries) (originalMacroTrail actual) = True))
    (Either
      (Not (phaseScanOk (fst fixtureDictionaries) (snd fixtureDictionaries)
        (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) = True))
      (Either
        (anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries)
          (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual))
          (transitionCount (passagePrefix (reachedPassage actual))) = Nothing)
        (AnchoredPacketMacro actual)))

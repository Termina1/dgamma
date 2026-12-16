module DGamma.L2R75AssessPacketMacro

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
import DGamma.L2R72RecheckRestoredPhases
import DGamma.L2R75BuildAnchoredMacro
import DGamma.L2R75PacketMacroAssessment

%default total
%unbound_implicits off

||| Executable check, in order: original scanner, actual restored scanner,
||| then the observed anchor of the actual earlier Root. No candidate
||| intermediate tape or primitive move is silently admitted by this test.
export
assessPacketMacro :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) -> PacketMacroAssessment actual
assessPacketMacro actual = case decEq @{the (DecEq Bool) %search}
  (phaseScanOk (fst fixtureDictionaries) (snd fixtureDictionaries) (originalMacroTrail actual)) True of
    No refused => MkPacketMacroAssessment (Left refused)
    Yes oldChecked => case recheckRestoredPhases actual of
      No refused => MkPacketMacroAssessment (Right (Left refused))
      Yes newChecked => observe (anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries)
        (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual))
        (transitionCount (passagePrefix (reachedPassage actual)))) Refl oldChecked newChecked
  where
    observe : (seen : Maybe Nat) ->
      (observed : anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries)
        (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual))
        (transitionCount (passagePrefix (reachedPassage actual))) = seen) ->
      (0 oldChecked : phaseScanOk (fst fixtureDictionaries) (snd fixtureDictionaries) (originalMacroTrail actual) = True) ->
      (0 newChecked : phaseScanOk (fst fixtureDictionaries) (snd fixtureDictionaries)
        (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) = True) ->
      PacketMacroAssessment actual
    observe Nothing observed _ _ = MkPacketMacroAssessment (Right (Right (Left observed)))
    observe (Just anchor) observed oldChecked newChecked =
      MkPacketMacroAssessment (Right (Right (Right (buildAnchoredMacro actual anchor observed oldChecked newChecked))))

module DGamma.L2R75BuildAnchoredMacro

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
import DGamma.L2R74NativeCatalogLex
import DGamma.L2R75PacketMacroMove
import DGamma.L2R75TapePhaseEvidence
import Data.List
import Data.List.Elem
import DGamma.L2R5RootCatalog
import DGamma.L2R6ForcedScan
import DGamma.L2R73AcceptedAnchorSeed
import DGamma.L2R73CertifiedSeedPhase
import DGamma.L2R73CheckedRestoredForcedPhases
import DGamma.L2R75ExactPacketLex
import DGamma.L2R75BuildPacketMacro
import DGamma.L2R75TapePhasesFromCheck
import DGamma.L2R75AnchoredPacketMacro

%default total
%unbound_implicits off

||| There is no inference of whole scanner truth from the local square or
||| the exact-five gap. Each phase family consumes its own positive check.
export
buildAnchoredMacro :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) -> (anchor : Nat) ->
  (0 anchored : anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries)
    (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual))
    (transitionCount (passagePrefix (reachedPassage actual))) = Just anchor) ->
  (0 oldChecked : phaseScanOk (fst fixtureDictionaries) (snd fixtureDictionaries) (originalMacroTrail actual) = True) ->
  (0 newChecked : phaseScanOk (fst fixtureDictionaries) (snd fixtureDictionaries)
    (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) = True) ->
  AnchoredPacketMacro actual
buildAnchoredMacro {run} actual anchor anchored oldChecked newChecked = MkAnchoredPacketMacro
  (buildPacketMacro actual) anchor anchored (exactPacketLex actual anchor anchored)
  (tapePhasesFromCheck run (fst fixtureDictionaries) (snd fixtureDictionaries) (originalMacroTrail actual) oldChecked)
  (MkTapePhaseEvidence {ne = fst fixtureDictionaries} {ke = snd fixtureDictionaries}
    {trail = restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)} newChecked
    (\entry, member, forced => checkedRestoredForcedPhases actual newChecked entry member forced))

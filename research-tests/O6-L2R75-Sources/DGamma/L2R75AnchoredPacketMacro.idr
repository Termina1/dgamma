module DGamma.L2R75AnchoredPacketMacro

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

%default total
%unbound_implicits off

||| This is the scanner-admitted, anchored case only. The lex certificate
||| is about the actually requested Root and the actual two catalogs; the
||| phase evidence is rebuilt separately on each endpoint tape.
public export
record AnchoredPacketMacro
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String}
  {run : Transitions first oldEnd} {root : Nat} {comp : Component Bool (\_ => Unit) Unit String}
  (actual : RestoredPassage run root comp newEnd) where
  constructor MkAnchoredPacketMacro
  0 geometricMacro : PacketMacroMove actual
  macroAnchor : Nat
  0 macroAnchorExact : anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries)
    (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual))
    (transitionCount (passagePrefix (reachedPassage actual))) = Just macroAnchor
  0 macroLex : NativeCatalogLex (fst fixtureDictionaries) (snd fixtureDictionaries) (originalMacroTrail actual)
    (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) root
  0 macroOriginalPhases : TapePhaseEvidence (fst fixtureDictionaries) (snd fixtureDictionaries) (originalMacroTrail actual)
  0 macroRestoredPhases : TapePhaseEvidence (fst fixtureDictionaries) (snd fixtureDictionaries)
    (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual))

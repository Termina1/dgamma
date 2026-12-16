module DGamma.CP5L3R31InputResidentRosters

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R6AcceptedDiscardSides
import DGamma.CP5L3R6DiscardSideScan
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R11CheckedWordLive
import DGamma.CP5L3R11NativeScanUnique
import DGamma.CP5L3R11ScannerLiveProjection
import DGamma.CP5L3R11WordLiveEnvironment
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The live rosters of any accepted CP3 inputs on these two exact tapes
||| coincide with the two independently scanned checked words. This need
||| not equate any scanner proof or classify any closing birth.
public export
0 l3r31InputResidentRosters :
  (inputs : SameOrchestrationModuloGenerated (the (DecEq Nat) %search) (the (DecEq Void) %search)
    (DPair.fst (DPair.snd (l3r21RetainedReach False))) (DPair.fst (DPair.snd (l3r21RetainedReach True)))) ->
  ( leftFinalGenerations (generatedRegistrationTree inputs) =
      l3r11WordLiveEnvironment (the (DecEq Nat) %search) 0 [] (l3r21RetainedWord False),
    rightFinalGenerations (generatedRegistrationTree inputs) =
      l3r11WordLiveEnvironment (the (DecEq Nat) %search) 0 [] (l3r21RetainedWord True) )
l3r31InputResidentRosters inputs = case l3r6AcceptedDiscardSides
  (generationTraceCorrespondence (generatedRegistrationTree inputs)) of
    (scanL, scanR) => (readSide False scanL, readSide True scanR)
  where
    0 readSide : (side : Bool) -> {finalIndex : RegistrationIndexState Nat} ->
      L3R6DiscardSideScan (the (DecEq Nat) %search) 0 emptyRegistrationIndex
        (DPair.fst (DPair.snd (l3r21RetainedReach side))) finalIndex ->
      indexedLiveGenerations finalIndex =
        l3r11WordLiveEnvironment (the (DecEq Nat) %search) 0 [] (l3r21RetainedWord side)
    readSide side accepted = case l3r11ScannerLiveProjection accepted of
      (_ ** projected) => case l3r11CheckedWordLive 0 [] (DPair.snd (DPair.snd (l3r21RetainedReach side))) of
        (_ ** native) => snd (l3r11NativeScanUnique projected native)

module DGamma.CP5L3R30RightScannerLive

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R6DiscardSideScan
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R11CheckedWordLive
import DGamma.CP5L3R11NativeScanUnique
import DGamma.CP5L3R11ScannerLiveProjection
import DGamma.CP5L3R11WordLiveEnvironment
import DGamma.CP5L3R28RightReach
import DGamma.CP5L3R30RightWordLive
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Any supplied unilateral projection of an accepted scanner has exactly
||| the right tape's native roster, irrespective of how births were matched.
public export
0 l3r30RightScannerLive : {finalIndex : RegistrationIndexState Nat} ->
  L3R6DiscardSideScan (the (DecEq Nat) %search) 0 emptyRegistrationIndex
    (DPair.fst (DPair.snd l3r28RightReach)) finalIndex ->
  indexedLiveGenerations finalIndex =
    [(0, MkRegistrationGeneration 0 0), (2, MkRegistrationGeneration 2 4)]
l3r30RightScannerLive accepted = case l3r11ScannerLiveProjection accepted of
  (_ ** projected) => case l3r11CheckedWordLive 0 [] (DPair.snd (DPair.snd l3r28RightReach)) of
    (_ ** native) => trans (snd (l3r11NativeScanUnique projected native)) l3r30RightWordLive

module DGamma.CP5L3R11CrossedScannerLive

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R6DiscardSideScan
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R11CheckedWordLive
import DGamma.CP5L3R11CrossedLiveWord
import DGamma.CP5L3R11NativeScanUnique
import DGamma.CP5L3R11ScannerLiveProjection
import DGamma.CP5L3R11WordLiveEnvironment
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| For either original, the projection of any supplied scanner has the four
||| authentic current generations. Its choices cannot alter the live index.
public export
0 l3r11CrossedScannerLive : (side : Bool) -> {finalIndex : RegistrationIndexState Nat} ->
  L3R6DiscardSideScan (the (DecEq Nat) %search) 0
    (the (RegistrationIndexState Nat) DGamma.CP3.emptyRegistrationIndex)
    (DPair.fst (DPair.snd (l3r7FixtureReach side))) finalIndex ->
  indexedLiveGenerations finalIndex =
  [(0, MkRegistrationGeneration 0 0), (1, MkRegistrationGeneration 1 2),
   (2, MkRegistrationGeneration 2 4), (3, MkRegistrationGeneration 3 8)]
l3r11CrossedScannerLive side accepted =
  case l3r11ScannerLiveProjection accepted of
    (_ ** projected) => case l3r11CheckedWordLive 0 [] (DPair.snd (DPair.snd (l3r7FixtureReach side))) of
      (_ ** native) => trans (snd (l3r11NativeScanUnique projected native)) (l3r11CrossedLiveWord side)

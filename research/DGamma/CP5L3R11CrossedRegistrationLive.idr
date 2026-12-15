module DGamma.CP5L3R11CrossedRegistrationLive

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R6AcceptedDiscardSides
import DGamma.CP5L3R6DiscardSideScan
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R11CrossedScannerLive
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Read the public current-index fields of the supplied registration tree.
||| No endpoint renaming or canonical schedule is needed to fix these stamps.
public export
0 l3r11CrossedRegistrationLive : (sideL, sideR : Bool) ->
  {mapping : RegistrationGenerationBijection Nat} ->
  (registered : RegistrationCorrespondenceByGeneration (the (DecEq Nat) %search) mapping
    (DPair.fst (DPair.snd (l3r7FixtureReach sideL))) (DPair.fst (DPair.snd (l3r7FixtureReach sideR)))) ->
  ( leftFinalGenerations registered =
      [(0, MkRegistrationGeneration 0 0), (1, MkRegistrationGeneration 1 2),
       (2, MkRegistrationGeneration 2 4), (3, MkRegistrationGeneration 3 8)],
    rightFinalGenerations registered =
      [(0, MkRegistrationGeneration 0 0), (1, MkRegistrationGeneration 1 2),
       (2, MkRegistrationGeneration 2 4), (3, MkRegistrationGeneration 3 8)])
l3r11CrossedRegistrationLive sideL sideR registered =
  case l3r6AcceptedDiscardSides (generationTraceCorrespondence registered) of
    (scanL, scanR) => (l3r11CrossedScannerLive sideL scanL, l3r11CrossedScannerLive sideR scanR)

module DGamma.CP5L3R11CrossedFixedTargetRejected

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R7SiblingRenamings
import DGamma.CP5L3R11CrossedOneTwoRowRejected
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The proposed fixed name map cannot compare the ORIGINAL endpoints of
||| these tapes modulo vestigial fibers. This conditional rejection tests the
||| target, not existence of the original O21 arguments or other name maps.
public export
0 l3r11CrossedFixedTargetRejected : (sideL, sideR : Bool) ->
  {generationMap : RegistrationGenerationBijection Nat} ->
  (registered : RegistrationCorrespondenceByGeneration (the (DecEq Nat) %search) generationMap
    (DPair.fst (DPair.snd (l3r7FixtureReach sideL))) (DPair.fst (DPair.snd (l3r7FixtureReach sideR)))) ->
  SystemEquivalentByRenamingModuloVestigial Nat Void Unit Void (const Unit)
    (the (DecEq Nat) %search) (the (DecEq Void) %search) registered (fst l3r7SiblingRenamings) -> Void
l3r11CrossedFixedTargetRejected sideL sideR registered target =
  l3r11CrossedOneTwoRowRejected sideL sideR registered (fst l3r7SiblingRenamings) Refl
    (controlsModuloVestigial target 1)

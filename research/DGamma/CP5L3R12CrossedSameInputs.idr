module DGamma.CP5L3R12CrossedSameInputs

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
import DGamma.CP5L3R11CrossedCurrentRenaming
import DGamma.CP5L3R12CoupleExternalBirths
import DGamma.CP5L3R12CrossedExternalWord
import DGamma.CP5L3R12CrossedNativeLeg
import DGamma.CP5L3R12CrossedRootStamp
import DGamma.CP5L3R12PairExternalWords
import DGamma.CP5L3R12RegisterNativeLegs
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Produce the entire native CP3 same-inputs record, with its designated
||| historical and current maps. A9, independent canonical capital, and the
||| other O21 inputs are separate and are not supplied by this result.
public export
0 l3r12CrossedSameInputs : (sideL, sideR : Bool) ->
  (inputs : SameOrchestrationModuloGenerated (the (DecEq Nat) %search) (the (DecEq Void) %search)
    (DPair.fst (DPair.snd (l3r7FixtureReach sideL))) (DPair.fst (DPair.snd (l3r7FixtureReach sideR))) **
    (generatedGenerationBijection inputs = snd l3r7SiblingRenamings,
     currentNameBijection (endpointRenaming inputs) = fst l3r7SiblingRenamings))
l3r12CrossedSameInputs sideL sideR =
  assemble (l3r12RegisterNativeLegs (snd l3r7SiblingRenamings) (l3r12CrossedNativeLeg sideL) (l3r12CrossedNativeLeg sideR))
  where
    0 assemble : RegistrationCorrespondenceByGeneration (the (DecEq Nat) %search) (snd l3r7SiblingRenamings)
      (DPair.fst (DPair.snd (l3r7FixtureReach sideL))) (DPair.fst (DPair.snd (l3r7FixtureReach sideR))) ->
      (inputs : SameOrchestrationModuloGenerated (the (DecEq Nat) %search) (the (DecEq Void) %search)
        (DPair.fst (DPair.snd (l3r7FixtureReach sideL))) (DPair.fst (DPair.snd (l3r7FixtureReach sideR))) **
        (generatedGenerationBijection inputs = snd l3r7SiblingRenamings,
         currentNameBijection (endpointRenaming inputs) = fst l3r7SiblingRenamings))
    assemble registered = case l3r11CrossedCurrentRenaming sideL sideR registered of
      (current ** fixed) =>
        (MkSameOrchestrationModuloGenerated (snd l3r7SiblingRenamings)
          (l3r12PairExternalWords (l3r12CrossedExternalWord sideL) (l3r12CrossedExternalWord sideR))
          (l3r12CoupleExternalBirths {mapping = snd l3r7SiblingRenamings}
            (l3r12CrossedExternalWord sideL) (l3r12CrossedExternalWord sideR) l3r12CrossedRootStamp)
          registered current ** (Refl, fixed))

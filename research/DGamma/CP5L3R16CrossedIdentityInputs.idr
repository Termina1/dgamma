module DGamma.CP5L3R16CrossedIdentityInputs

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R12CoupleExternalBirths
import DGamma.CP5L3R12CrossedExternalWord
import DGamma.CP5L3R12CrossedNativeLeg
import DGamma.CP5L3R12PairExternalWords
import DGamma.CP5L3R12RegisterNativeLegs
import DGamma.CP5L3R16CrossedCurrentIdentity
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Alternative genuine CP3 input on the same originals. Historical root
||| birth coupling and both maps are identity; generated births still use
||| the exact same native discard decisions, not newly paired CP3 events.
public export
0 l3r16CrossedIdentityInputs : (sideL, sideR : Bool) ->
  (inputs : SameOrchestrationModuloGenerated (the (DecEq Nat) %search) (the (DecEq Void) %search)
    (DPair.fst (DPair.snd (l3r7FixtureReach sideL))) (DPair.fst (DPair.snd (l3r7FixtureReach sideR))) **
    (generatedGenerationBijection inputs = identityRegistrationGenerationBijection,
     currentNameBijection (endpointRenaming inputs) = identityNameBijection))
l3r16CrossedIdentityInputs sideL sideR = assemble
  (l3r12RegisterNativeLegs identityRegistrationGenerationBijection
    (l3r12CrossedNativeLeg sideL) (l3r12CrossedNativeLeg sideR))
  where
    0 assemble : RegistrationCorrespondenceByGeneration (the (DecEq Nat) %search) identityRegistrationGenerationBijection
      (DPair.fst (DPair.snd (l3r7FixtureReach sideL))) (DPair.fst (DPair.snd (l3r7FixtureReach sideR))) ->
      (inputs : SameOrchestrationModuloGenerated (the (DecEq Nat) %search) (the (DecEq Void) %search)
        (DPair.fst (DPair.snd (l3r7FixtureReach sideL))) (DPair.fst (DPair.snd (l3r7FixtureReach sideR))) **
        (generatedGenerationBijection inputs = identityRegistrationGenerationBijection,
         currentNameBijection (endpointRenaming inputs) = identityNameBijection))
    assemble registered = case l3r16CrossedCurrentIdentity sideL sideR registered of
      (current ** fixed) =>
        (MkSameOrchestrationModuloGenerated identityRegistrationGenerationBijection
          (l3r12PairExternalWords (l3r12CrossedExternalWord sideL) (l3r12CrossedExternalWord sideR))
          (l3r12CoupleExternalBirths {mapping = identityRegistrationGenerationBijection}
            (l3r12CrossedExternalWord sideL) (l3r12CrossedExternalWord sideR) (\_, _, _, _ => Refl))
          registered current ** (Refl, fixed))

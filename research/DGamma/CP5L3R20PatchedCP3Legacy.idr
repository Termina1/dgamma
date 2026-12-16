module DGamma.CP5L3R20PatchedCP3Legacy

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R7SiblingRenamings
import DGamma.CP5L3R12CrossedSameInputs
import DGamma.CP5L3R13CrossedCanonicalCapitalObligation
import DGamma.CP5L3R14CrossedCapitalsGivenNativeInputs
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R15CrossedCapitals
import DGamma.CP5L3R15CrossedNativeInputs
import DGamma.CP5L3R18ChosenEndpoint
import DGamma.CP5L3R19CP3Premises
import DGamma.CP5L3R19ChosenConfluenceResult
import DGamma.CP5L3R19SiblingPatchedMap
import DGamma.CP5L3R20PatchedScopedEndpoint
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Restricted chosen-map CP3 result on the actual R12 input, with both
||| R15 schedules and the R19 computed finite permutation as the output.
public export
0 l3r20PatchedCP3Legacy :
  (0 premises : L3R19CP3Premises (the (DecEq Nat) %search) (the (DecEq Void) %search) l3r14CrossedProtocol
    (DPair.fst (DPair.snd (l3r7FixtureReach False))) (DPair.fst (DPair.snd (l3r7FixtureReach True)))) ->
  (result : L3R19ChosenConfluenceResult Nat Void Unit Void (const Unit) l3r14CrossedProtocol
    (the (DecEq Nat) %search) (the (DecEq Void) %search) (DPair.fst (l3r12CrossedSameInputs False True)) **
    chosen (chosenControl result) = l3r19SiblingPatchedMap)
l3r20PatchedCP3Legacy _ = case l3r20PatchedScopedEndpoint of
  (endpoint ** exactMap) =>
    (MkL3R19ChosenConfluenceResult
      (capitalCanonicalSchedule (fst (DPair.snd l3r15CrossedCapitals)))
      (capitalCanonicalSchedule (snd (DPair.snd l3r15CrossedCapitals)))
      (generatedRegistrationTree (DPair.fst (l3r12CrossedSameInputs False True)))
      Refl endpoint ** exactMap)

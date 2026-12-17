module DGamma.CP5L3R19ChosenCrossedLegacy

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
import DGamma.CP5L3R18CrossedChosenEndpoint
import DGamma.CP5L3R19CP3Premises
import DGamma.CP5L3R19ChosenConfluenceResult
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Restricted body of B on the actual R12 input, not literal identity
||| history. The result uses the hand-selected R18 identity raw map and
||| the two R15 schedules, including their common protocol.
public export
0 l3r19ChosenCrossedLegacy :
  (0 premises : L3R19CP3Premises (the (DecEq Nat) %search) (the (DecEq Void) %search) l3r14CrossedProtocol
    (DPair.fst (DPair.snd (l3r7FixtureReach False))) (DPair.fst (DPair.snd (l3r7FixtureReach True)))) ->
  (result : L3R19ChosenConfluenceResult Nat Void Unit Void (const Unit) l3r14CrossedProtocol
    (the (DecEq Nat) %search) (the (DecEq Void) %search) (DPair.fst (l3r12CrossedSameInputs False True)) **
    chosen (chosenControl result) = identityNameBijection)
l3r19ChosenCrossedLegacy _ = case l3r18CrossedChosenEndpoint of
  (endpoint ** identity) =>
    (MkL3R19ChosenConfluenceResult
      (capitalCanonicalSchedule (fst (DPair.snd l3r15CrossedCapitals)))
      (capitalCanonicalSchedule (snd (DPair.snd l3r15CrossedCapitals)))
      (generatedRegistrationTree (DPair.fst (l3r12CrossedSameInputs False True)))
      Refl endpoint ** identity)

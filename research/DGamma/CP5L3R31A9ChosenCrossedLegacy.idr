module DGamma.CP5L3R31A9ChosenCrossedLegacy

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R7SiblingRenamings
import DGamma.CP5L3R12CrossedSameInputs
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R18ChosenEndpoint
import DGamma.CP5L3R19CP3Premises
import DGamma.CP5L3R19ChosenConfluenceResult
import DGamma.CP5L3R19SiblingPatchedMap
import DGamma.CP5L3R20PatchedCP3Legacy
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Fixture-restricted twin: actual A9 is on the supplied R12 history,
||| not on the patched raw map. The original R19 result is recovered by
||| the checked R20 producer on this pair; its local proof does not need A9.
public export
0 l3r31A9ChosenCrossedLegacy :
  (0 premises : L3R19CP3Premises (the (DecEq Nat) %search) (the (DecEq Void) %search) l3r14CrossedProtocol
    (DPair.fst (DPair.snd (l3r7FixtureReach False))) (DPair.fst (DPair.snd (l3r7FixtureReach True)))) ->
  (0 actualA9 : GeneratedOrchestrationMatched Nat Void Unit Void (const Unit) (the (DecEq Nat) %search)
    (DPair.fst (DPair.snd (l3r7FixtureReach False))) (DPair.fst (DPair.snd (l3r7FixtureReach True)))
    (generatedGenerationBijection (DPair.fst (l3r12CrossedSameInputs False True)))) ->
  (result : L3R19ChosenConfluenceResult Nat Void Unit Void (const Unit) l3r14CrossedProtocol
    (the (DecEq Nat) %search) (the (DecEq Void) %search) (DPair.fst (l3r12CrossedSameInputs False True)) **
    chosen (chosenControl result) = l3r19SiblingPatchedMap)
l3r31A9ChosenCrossedLegacy premises _ = l3r20PatchedCP3Legacy premises

module DGamma.CP5L3R31CrossedA9PatchedEndpoint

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
import DGamma.CP5L3R13CrossedAcceptedA9
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R19CP3Premises
import DGamma.CP5L3R19CrossedCP3Premises
import DGamma.CP5L3R19SiblingPatchedMap
import DGamma.CP5L3R20PatchedExactEndpoint
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| On the original R7 crossed fixture, gather all R19 premises, physical
||| R13 A9 at that exact supplied history, and R20's exact endpoint at the
||| computed patch. This alone does not provide both scopes or schedules.
public export
0 l3r31CrossedA9PatchedEndpoint :
  ( L3R19CP3Premises (the (DecEq Nat) %search) (the (DecEq Void) %search) l3r14CrossedProtocol
      (DPair.fst (DPair.snd (l3r7FixtureReach False))) (DPair.fst (DPair.snd (l3r7FixtureReach True))),
    GeneratedOrchestrationMatched Nat Void Unit Void (const Unit) (the (DecEq Nat) %search)
      (DPair.fst (DPair.snd (l3r7FixtureReach False))) (DPair.fst (DPair.snd (l3r7FixtureReach True)))
      (generatedGenerationBijection (DPair.fst (l3r12CrossedSameInputs False True))),
    SystemEquivalentByRenamingModuloVestigial Nat Void Unit Void (const Unit)
      (the (DecEq Nat) %search) (the (DecEq Void) %search)
      (generatedRegistrationTree (DPair.fst (l3r12CrossedSameInputs False True)))
      l3r19SiblingPatchedMap )
l3r31CrossedA9PatchedEndpoint = (l3r19CrossedCP3Premises, l3r13CrossedAcceptedA9, l3r20PatchedExactEndpoint)

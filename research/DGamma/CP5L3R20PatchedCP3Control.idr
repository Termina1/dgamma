module DGamma.CP5L3R20PatchedCP3Control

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
import DGamma.CP5L3R18ChosenEndpoint
import DGamma.CP5L3R19CP3Premises
import DGamma.CP5L3R19ChosenConfluenceResult
import DGamma.CP5L3R19CrossedCP3Premises
import DGamma.CP5L3R19SiblingPatchedMap
import DGamma.CP5L3R20PatchedCP3Legacy
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| All old CP3 premises and genuine A9 on the crossed input, together
||| with the chosen CP3 result at the actual computed output map.
public export
0 l3r20PatchedCP3Control :
  ( L3R19CP3Premises (the (DecEq Nat) %search) (the (DecEq Void) %search) l3r14CrossedProtocol
      (DPair.fst (DPair.snd (l3r7FixtureReach False))) (DPair.fst (DPair.snd (l3r7FixtureReach True))),
    GeneratedOrchestrationMatched Nat Void Unit Void (const Unit) (the (DecEq Nat) %search)
      (DPair.fst (DPair.snd (l3r7FixtureReach False))) (DPair.fst (DPair.snd (l3r7FixtureReach True)))
      (generatedGenerationBijection (DPair.fst (l3r12CrossedSameInputs False True))),
    (result : L3R19ChosenConfluenceResult Nat Void Unit Void (const Unit) l3r14CrossedProtocol
      (the (DecEq Nat) %search) (the (DecEq Void) %search) (DPair.fst (l3r12CrossedSameInputs False True)) **
      chosen (chosenControl result) = l3r19SiblingPatchedMap) )
l3r20PatchedCP3Control =
  (l3r19CrossedCP3Premises, l3r13CrossedAcceptedA9, l3r20PatchedCP3Legacy l3r19CrossedCP3Premises)

module DGamma.CP5L3R13CrossedOriginalDiagnostics

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R7SiblingRenamings
import DGamma.CP5L3R12CrossedSameInputs
import DGamma.CP5L3R12CrossedAcceptedTargetRejected
import DGamma.CP5L3R12CrossedUniqueInsertions
import DGamma.CP5L3R13CrossedAcceptedA9
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| All closed evidence here concerns the actual R12 inputs. This is not a
||| full O21 instance: neither of the independent canonical capitals is given.
public export
0 l3r13CrossedOriginalDiagnostics :
  ( UniqueRawNameInsertions Nat Void Unit Void (const Unit) (the (DecEq Nat) %search) (the (DecEq Void) %search)
      (DPair.fst (DPair.snd (l3r7FixtureReach False))),
    UniqueRawNameInsertions Nat Void Unit Void (const Unit) (the (DecEq Nat) %search) (the (DecEq Void) %search)
      (DPair.fst (DPair.snd (l3r7FixtureReach True))),
    GeneratedOrchestrationMatched Nat Void Unit Void (const Unit) (the (DecEq Nat) %search)
      (DPair.fst (DPair.snd (l3r7FixtureReach False))) (DPair.fst (DPair.snd (l3r7FixtureReach True)))
      (generatedGenerationBijection (DPair.fst (l3r12CrossedSameInputs False True))),
    Not (SystemEquivalentByRenamingModuloVestigial Nat Void Unit Void (const Unit)
      (the (DecEq Nat) %search) (the (DecEq Void) %search)
      (generatedRegistrationTree (DPair.fst (l3r12CrossedSameInputs False True)))
      (currentNameBijection (endpointRenaming (DPair.fst (l3r12CrossedSameInputs False True))))))
l3r13CrossedOriginalDiagnostics =
  (l3r12CrossedUniqueInsertions False, l3r12CrossedUniqueInsertions True,
   l3r13CrossedAcceptedA9, l3r12CrossedAcceptedTargetRejected False True)

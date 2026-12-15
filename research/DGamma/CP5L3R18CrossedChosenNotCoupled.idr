module DGamma.CP5L3R18CrossedChosenNotCoupled

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R7SiblingRenamings
import DGamma.CP5L3R12CrossedSameInputs
import DGamma.CP5L3R13CrossedAcceptedA9
import DGamma.CP5L3R16CrossedA9CoupledTargetRejected
import DGamma.CP5L3R18ChosenEndpoint
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| On the original crossed history, no valid chosen endpoint can be
||| rewrapped under the old fully coupled CP3 interface. B keeps genuine
||| A9 on history, but its output raw bijection has a different contract.
public export
0 l3r18CrossedChosenNotCoupled :
  (result : L3R18ChosenEndpoint (the (DecEq Nat) %search) (the (DecEq Void) %search)
    (DPair.fst (l3r12CrossedSameInputs False True))) ->
  (coupled : CurrentEndpointRenaming (the (DecEq Nat) %search) (the (DecEq Void) %search)
    (generatedGenerationBijection (DPair.fst (l3r12CrossedSameInputs False True)))
    (DPair.fst (DPair.snd (l3r7FixtureReach False))) (DPair.fst (DPair.snd (l3r7FixtureReach True)))
    (generatedRegistrationTree (DPair.fst (l3r12CrossedSameInputs False True)))) ->
  Not (currentNameBijection coupled = chosen result)
l3r18CrossedChosenNotCoupled result coupled same =
  l3r16CrossedA9CoupledTargetRejected
    (generatedRegistrationTree (DPair.fst (l3r12CrossedSameInputs False True))) coupled l3r13CrossedAcceptedA9
    (generatedRegistrationTree (DPair.fst (l3r12CrossedSameInputs False True)))
    (replace {p = SystemEquivalentByRenamingModuloVestigial Nat Void Unit Void (const Unit)
      (the (DecEq Nat) %search) (the (DecEq Void) %search)
      (generatedRegistrationTree (DPair.fst (l3r12CrossedSameInputs False True)))} (sym same) (chosenEndpoint result))

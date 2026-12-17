module DGamma.CP5L3R19ChosenNoCoupledAdapter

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
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R14VoidKeyProtocol
import DGamma.CP5L3R16CrossedA9CoupledTargetRejected
import DGamma.CP5L3R18ChosenEndpoint
import DGamma.CP5L3R19ChosenConfluenceResult
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Reindexing the old endpoint type alone would not permit repackaging
||| with the old current coupling at that very chosen map. The old result
||| may have a different registration tree; the actual A9 history remains.
||| CP3's constructor itself does not impose the extra field equality.
public export
0 l3r19ChosenNoCoupledAdapter :
  (modern : L3R19ChosenConfluenceResult Nat Void Unit Void (const Unit) l3r14CrossedProtocol
    (the (DecEq Nat) %search) (the (DecEq Void) %search) (DPair.fst (l3r12CrossedSameInputs False True))) ->
  (old : ConfluenceResult Nat Void Unit Void (const Unit) l3r14CrossedProtocol
    (the (DecEq Nat) %search) (the (DecEq Void) %search)
    (DPair.fst (DPair.snd (l3r7FixtureReach False))) (DPair.fst (DPair.snd (l3r7FixtureReach True)))
    (generatedGenerationBijection (DPair.fst (l3r12CrossedSameInputs False True))) (chosen (chosenControl modern))) ->
  Not (currentNameBijection (finalEndpointRenaming old) = chosen (chosenControl modern))
l3r19ChosenNoCoupledAdapter modern old same =
  l3r16CrossedA9CoupledTargetRejected
    {historical = generatedGenerationBijection (DPair.fst (l3r12CrossedSameInputs False True))}
    {targetHistory = generatedGenerationBijection (DPair.fst (l3r12CrossedSameInputs False True))}
    (finalRegistrationCorrespondence old) (finalEndpointRenaming old)
    l3r13CrossedAcceptedA9 (finalRegistrationCorrespondence old)
    (replace {p = SystemEquivalentByRenamingModuloVestigial Nat Void Unit Void (const Unit)
      (the (DecEq Nat) %search) (the (DecEq Void) %search) (finalRegistrationCorrespondence old)}
      (sym same) (finalEndpointsEquivalent old))

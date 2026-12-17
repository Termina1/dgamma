module DGamma.CP5L3R19ChosenNoFixedAdapter

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R7SiblingRenamings
import DGamma.CP5L3R12CrossedSameInputs
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R14VoidKeyProtocol
import DGamma.CP5L3R16CrossedResultRejected
import DGamma.CP5L3R19ChosenConfluenceResult
import DGamma.CP5L3R19ChosenCrossedLegacy
import DGamma.CP5L3R19CrossedCP3Premises
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| No B-to-old-result adapter even at this one inhabited B input. The
||| old result may pick any registration tree under the supplied history,
||| but its endpoint equivalence is still indexed by the input raw map.
public export
0 l3r19ChosenNoFixedAdapter : Not
  (L3R19ChosenConfluenceResult Nat Void Unit Void (const Unit) l3r14CrossedProtocol
    (the (DecEq Nat) %search) (the (DecEq Void) %search) (DPair.fst (l3r12CrossedSameInputs False True)) ->
   ConfluenceResult Nat Void Unit Void (const Unit) l3r14CrossedProtocol
    (the (DecEq Nat) %search) (the (DecEq Void) %search)
    (DPair.fst (DPair.snd (l3r7FixtureReach False))) (DPair.fst (DPair.snd (l3r7FixtureReach True)))
    (generatedGenerationBijection (DPair.fst (l3r12CrossedSameInputs False True)))
    (currentNameBijection (endpointRenaming (DPair.fst (l3r12CrossedSameInputs False True)))))
l3r19ChosenNoFixedAdapter adapter =
  l3r16CrossedResultRejected False True {protocol = l3r14CrossedProtocol}
    {generationMap = generatedGenerationBijection (DPair.fst (l3r12CrossedSameInputs False True))}
    {currentMap = currentNameBijection (endpointRenaming (DPair.fst (l3r12CrossedSameInputs False True)))}
    (snd (DPair.snd (l3r12CrossedSameInputs False True)))
    (adapter (DPair.fst (l3r19ChosenCrossedLegacy l3r19CrossedCP3Premises)))

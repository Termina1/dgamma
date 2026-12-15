module DGamma.CP5L3R13CrossedAcceptedA9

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
import DGamma.CP5L3R13CrossedAuthenticA9
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Use the generation map of the very CP3 inputs produced in R12.
public export
0 l3r13CrossedAcceptedA9 :
  GeneratedOrchestrationMatched Nat Void Unit Void (const Unit) (the (DecEq Nat) %search)
    (DPair.fst (DPair.snd (l3r7FixtureReach False))) (DPair.fst (DPair.snd (l3r7FixtureReach True)))
    (generatedGenerationBijection (DPair.fst (l3r12CrossedSameInputs False True)))
l3r13CrossedAcceptedA9 = applyObserved (l3r12CrossedSameInputs False True)
  where
    0 applyObserved :
      (observed : (inputs : SameOrchestrationModuloGenerated (the (DecEq Nat) %search) (the (DecEq Void) %search)
        (DPair.fst (DPair.snd (l3r7FixtureReach False))) (DPair.fst (DPair.snd (l3r7FixtureReach True))) **
        (generatedGenerationBijection inputs = snd l3r7SiblingRenamings,
         currentNameBijection (endpointRenaming inputs) = fst l3r7SiblingRenamings))) ->
      GeneratedOrchestrationMatched Nat Void Unit Void (const Unit) (the (DecEq Nat) %search)
        (DPair.fst (DPair.snd (l3r7FixtureReach False))) (DPair.fst (DPair.snd (l3r7FixtureReach True)))
        (generatedGenerationBijection (DPair.fst observed))
    applyObserved (inputs ** (namedGeneration, _)) =
      replace {p = GeneratedOrchestrationMatched Nat Void Unit Void (const Unit) (the (DecEq Nat) %search)
        (DPair.fst (DPair.snd (l3r7FixtureReach False))) (DPair.fst (DPair.snd (l3r7FixtureReach True)))}
        (sym namedGeneration) l3r13CrossedAuthenticA9
